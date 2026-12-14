# Arithmetic Tensor Geometry

[![Tests](https://github.com/ItoMasaki/ArithmeticTensorGeometry/actions/workflows/tests.yml/badge.svg)](https://github.com/ItoMasaki/ArithmeticTensorGeometry/actions/workflows/tests.yml)

A Python library for planar shared-index tensors, exact cut ranks and finite two-error bounds. Includes an optional differentiable PyTorch backend.

**同じランクを持つテンソルでも、添字をどこで共有するかによって幾何学的なコストは変わります。** このライブラリでは、OpenAI のプレプリント [Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026) の有限次元の例を再現し、点の配置や添字の次元を変えて試せます。独立した実験用実装です。

## 最初の実験

Python 3.10 以上で、リポジトリのルートから実行します。

```bash
python -m pip install .
python examples/verify.py
python -m unittest discover -s tests -v
```

一辺が 1 の正三角形で、1 ビットを 2 頂点だけで共有する場合と、3 頂点すべてで共有する場合を比較します。

```python
from math import sqrt
from arithmetic_tensor_geometry import SharedIndex, SharedProduct

points = [(0, 0), (1, 0), (0.5, sqrt(3) / 2)]
wire = SharedProduct(points, [SharedIndex((0, 1), 2)])
triangle = SharedProduct(points, [SharedIndex((0, 1, 2), 2)])

print(wire.cost(), triangle.cost())     # 1.0 1.5
print(triangle.dense().shape)           # (2, 2, 2)
print(triangle.cut_rank([0]))           # 2
print(triangle.power(512).cost())       # 768.0
```

各 `SharedIndex(sites, dimension)` は、指定した点で同じ値を取る独立な添字です。点番号は 0 始まりです。同じ場所で共有する添字は一つの軸にまとめます。各軸の次元は、その点が使う添字の次元の積です。たとえば `wire * triangle` の形状は `(4, 4, 2)` です。

$$
Y=\bigotimes_\nu D_{I_\nu}(d_\nu),\qquad
D_I(d)=\sum_{j=1}^d\bigotimes_{i\in I} e_j,\qquad
w(Y)=\sum_\nu\Delta(I_\nu)\log_2 d_\nu .
$$

$\Delta(I)$ は対象点の凸包の周長の半分です。線分の場合はその長さ、1 点の場合は 0 です。コストの単位はビットと座標の長さの単位の積です。

## ランクだけでは区別できない例

[検証スクリプト](examples/verify.py) は、論文第 1 節の対角テンソル $D(32)$ と little Coppersmith–Winograd テンソル $U$ を構成します。$U$ は、1 頂点に固定ベクトルを置き、残りの 2 頂点に次元 31 のワイヤを張った項を、固定する頂点を変えて 3 通り足したものです。

| テンソル | 各頂点を切り離したときの行列ランク | 幾何学的な評価 |
| --- | --- | --- |
| $D(32)$ | 32, 32, 32 | $w(D)=7.500000$ |
| $U$ | 32, 32, 32 | $\mathcal P_2(U)\leq\log_2 31+1.5\log_2 3\approx 7.331640$ |

ランクは整数行列から厳密に計算します。$U$ の値は、3 項への分解と論文の和の不等式から得た**上界**です。上界がすでに $7.5$ より小さいため、両者に差があるとわかります。

`projected_cost(directions=2048)` でもコストを検算できます。直線の向きごとに分割位置を動かして $\log_2$ ランクを積分し、さらに角度を数値積分します。正三角形で 1 ビットを共有する場合、凸包の計算で 1.5、積分で約 1.50000002 になります。

## 2 種類の誤差

$Y=Z+G+L$ とし、$2^bZ$ が整数、$G$ の各成分が $2^q$ の整数倍とします。$L$ は通常のフロベニウスノルムで測る誤差です。下の例では $Y=I_2$ に対して、$Z$ のランクが 1 に下がります。

```python
from arithmetic_tensor_geometry import SharedIndex, SharedProduct, TwoErrorBound, exact_rank

y = SharedProduct([(0, 0), (1, 0)], [SharedIndex((0, 1), 2)])
z_scaled = [[16, -256], [-1, 16]]  # 2**b * Z
g = [[0, 16], [0, 0]]              # G はスケールしない
bound = TwoErrorBound.from_scaled(y, z_scaled, g, b=4, q=4)

print(bound.epsilon)                 # 0.044194...
print(bound.rank_lower_bound([0]))   # 0.982464...
print(exact_rank(z_scaled))          # 1
```

`from_scaled` は形状・整数性・整除条件を検査し、Python の多倍長整数で $2^bL$ を求めます。分母を払うときは、入力配列自体の整数オーバーフローにも注意してください。大きな整数には Python の `int` または NumPy の `dtype=object` が使えます。

| API | 計算内容と条件 |
| --- | --- |
| `TwoErrorBound(y, b, q, epsilon)` | 分解の条件を仮定して、密テンソルを作らずに評価。$b\ge0,\ q\ge1,\ 0\le\epsilon<1$ |
| `rank_lower_bound(left)` | 指定した分割での $Z$ の行列ランクの下界。整数への切り上げ前の値を返し、負の場合は 0 とする |
| `spectral_lower_bound()` | $\mathcal P_2(Z)$ の下界。エントロピーを使い、各頂点と重心を候補に集約コストの上界を計算 |
| `spectral_lower_bound(refined=False)` | 第 1 節の簡略版。ゼロ成分を含む全要素数と点集合の直径を使用 |
| `wire_lower_bound(m)` | $Z$ がワイヤ積に局所線形写像を適用した $m$ 項の和だと仮定し、その中の最大ワイヤコストの下界を計算 |

$\epsilon=\lVert L\rVert_F/\lVert Y\rVert_F$ として、スペクトル量とワイヤの下界には $\log_2(1+3\epsilon)+b/(b+q)<1$ が必要です。条件を満たさない場合は `ValueError` を送出します。スペクトル量の下界が負になる場合、その評価から有用な正の下界は得られません。

### 2×2 行列での検算

[テスト](tests/test_bounds.py)では、$(b,q)=(1,1),(2,3),(4,4)$ のそれぞれについて、$G/2^q$ と $2^bL$ の 8 成分を独立に $-1,0,1$ から選びます。合計 $3\times 3^8=19{,}683$ 通りです。

- 全ケースで行列式から求めたランクとランク下界を比較します。134 通りでランクが 2 から 1 に下がります。
- スペクトル下界の適用条件を満たす 6,723 通りでは、距離 1 の 2 点で成り立つ $\mathcal P_2(Z)=\log_2\mathrm{rank}(Z)$ とも照合します。

## PyTorch で配置を最適化する

```bash
python -m pip install ".[torch]"
python examples/optimize.py
python -m unittest discover -s tests -v
```

[最適化の例](examples/optimize.py) では、正三角形の 3 頂点と可動点を 3 本のワイヤで結びます。勾配降下で求めた可動点を重心と比較し、ワイヤの総延長が $\sqrt{3}$ に近づくことを検査します。

```python
import torch
from arithmetic_tensor_geometry import torch_backend

# 最初の実験で定義した triangle を使う
xy = torch.tensor(triangle.points, dtype=torch.float64, requires_grad=True)
loss = torch_backend.cost(triangle, xy)
loss.backward()
print(xy.grad)
```

凸包の頂点選択は CPU で行い、辺の長さは入力テンソル上で計算します。凸包の頂点が入れ替わる場所や点の衝突では微分が一意に定まらないことがあります。PyTorch がない環境ではこの追加テストのみスキップされます。

## 計算の範囲

- `cost()`、`cut_rank(left)` は添字の記述から計算します。`dense()` は要素数が既定で 100 万を超えると停止します。各軸では後に指定した添字ほど速く変わります。
- `flatten(tensor, left)` は左側の軸を行、残りを列にまとめます。`exact_rank(matrix)` は小規模な整数行列に対して有理数体上のランクを返します。一般の CP ランクは扱いません。
- `restrict(tensor, maps)` は各軸に 1 枚ずつ、形状 `(出力次元, 入力次元)` の行列を作用させます。NumPy と PyTorch の両方で利用できます。
- 距離、対数、ノルム比、下界の数値評価には浮動小数点を使用します。境界に近い値を厳密な証明として扱うことはできません。一般のテンソルに対する $\mathcal P_2$ の厳密計算、漸近定理の証明、数体上の比較定理は対象外です。

## 参照箇所

OpenAI, [*Arithmetic tensor geometry* (December 11, 2026)](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) ・ [LaTeX source](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex)

- `thm:geometric-cost`、`cor:no-saving` — 平面上のコストと 1 コピー当たりの下界
- `thm:robust-cut-rank` — 2 種類の誤差がある場合の行列ランク
- `modular:thm:modular-hyper` — エントロピーを使った下界の 2 進・平面の場合

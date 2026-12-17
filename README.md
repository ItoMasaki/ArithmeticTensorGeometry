# Arithmetic Tensor Geometry

[![Tests](https://github.com/ItoMasaki/ArithmeticTensorGeometry/actions/workflows/tests.yml/badge.svg)](https://github.com/ItoMasaki/ArithmeticTensorGeometry/actions/workflows/tests.yml)

A Python library for spectral bounds on placed tensors, exact costs of shared indices and finite abelian codes, and finite two-error bounds. The optional PyTorch backend optimizes CP decompositions and local maps. Lean checks spectral bounds, exported certificates and all 255 nonzero binary 2×2×2 inputs on a unit equilateral triangle.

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

平面上では $\Delta(I)$ は対象点の凸包の周長の半分です。線分の場合はその長さ、1 点の場合は 0 です。コストの単位はビットと座標の長さの単位の積です。

## v0.8.13　モジュラースペクトル空間の構成とユークリッド平坦の存在証明に向けた基礎形式化

**2点のモジュラースペクトル空間を具体的に構成し、v0.8.12 の最初の格子 `GridPoint 0` を追加仮定なしで証明しました。** 任意次元のユークリッド平坦の存在は未証明です。

### カットランクから距離を作る

点集合を空でない2組に分け、テンソルをこの分割で行列にしたときの有理数体上のランクを $\Phi$ とします。Lean で、混合誤差を許すモジュラー比較に対する単調性、テンソル積の乗法性、直和の加法性を証明しました。[2点ではこの評価が一意](lean/ModularPair.lean)です。[2点の空間](lean/ModularTwoSpace.lean)では、同じ場所に複数の添字が置かれる場合も扱えます。

一般の正規化されたスペクトル点に対し、共有範囲 $A$ と2点 $i,j$ の評価を次のように定義します。

$$
\delta(A)=\log_2\Phi(D_A(2)),\qquad d(i,j)=\delta(\{i,j\}).
$$

[三角不等式](lean/ModularMetric.lean)と[距離ゼロの重複点を取り除いても距離と幅が保存されること](lean/ModularQuotient.lean)を証明しました。一直線上の点では、どの共有範囲でも幅は両端の距離に一致します。[3点以上が相異なる場合](lean/ModularFlat.lean)、単一のカットでは同じ側の2点の距離がゼロになるため、全距離を再現できません。

### 線分上への点の挿入

既存の評価をすべて保ったまま、2点間を $\rho: (1-\rho)$ に分ける点を挿入する問題を扱います。実現できないと仮定すると、[スペクトルのコンパクト性](lean/ModularCompact.lean)により、有限個のテンソルで不成立を検出できます。さらに[1つの積と直和の比較](lean/ModularSeparation.lean)に集約でき、供給側の切り上げによる最大1ビットの損失を吸収できます。

[挿入の証明](lean/ModularSubdivision.lean)に残る仮定は次の2つです。

- `ReflectsStrict` は、すべてのスペクトル点で成り立つ厳密な不等式からモジュラー比較を導く性質です。2点の場合は証明済みです。
- `EliminatesSite` は、新しい点を消去し、2本の共有添字を既存の2点間の共有添字に置き換えてもモジュラー比較が保存される性質です。必要な[本数と丸め誤差の評価](lean/ModularRounding.lean)は証明済みです。2種類の誤差と係数の高さを制御する写像の構成が残っています。

この2条件があれば、[単位区間の任意の有限部分集合](lean/ModularInterval.lean)で、すべての距離と部分集合の幅を同時に実現できます。高次元については、[固定した格子で全共有範囲の幅を同時に任意精度で近似できることと、厳密な格子上のスペクトル点の存在が同値](lean/ModularGrid.lean)であることを示しました。

[証明の構成と原論文の対応箇所](lean/README.md#modular-spectral-spaces-v0813)

## v0.8.12　正規化された供給容量に対する漸近比較条件の一般証明

**正の幅を持つ任意の有限ユークリッド配置について、原論文のスペクトル点の存在定理を使うと漸近比較条件が成り立ちます。** Lean ではこの存在を [`GridPoint`](lean/GeoRateSpectral.lean) という仮定に切り分け、そこから正規化後の比較、厳密な `TargetTest`、高精度下界までを検証しました。スペクトル点の存在そのものの形式証明は残っています。

### 1つの有限な比較が持つ意味

分岐数を $M$、正の幅を $w_i$、全幅を $\delta>0$ とします。需要 $t$、供給 $x$、選択ビット数 $k$ に対して $T=\sum_i t_iw_i$、$B=\max_i x_iw_i$ と書きます。固定した共有範囲の族で、モジュラー比較が成立するすべての $(t,x,k)$ についての次の2条件は[同値](lean/PrecisionRateAmplify.lean)です。ここでは幅のユークリッド実現性を仮定しません。

| 条件 | 比較が成立したときの上界 |
| --- | --- |
| 漸近比較 `PeakRateTest` | 任意の $\varepsilon>0$ に対して、$t,x,k$ に依存しない $C_\varepsilon$ が存在し、$T\le(1+\varepsilon)(B+k\delta)+C_\varepsilon$ |
| 定数を固定した比較 | $T\le B+\delta(k+\log_2 M)$ |

したがって、**2行目の上界を破るモジュラー比較が1例あれば、漸近比較も破れます**。上界を検査する供給は $u_i(B)=\lfloor B/w_i\rfloor$ だけで十分です。対象は全予算にわたるため、有限個の成功例だけでは一般の成立を判定できません。

### ユークリッド配置で残る検査

[全配置・全共有範囲に対する漸近比較は、同じ範囲に対する厳密な対数和評価と同値](lean/GeoRateCriterion.lean)です。正規化で対数和が増える問題を、[分岐列と選択情報をまとめて符号化する証明](lean/PrecisionRateCode.lean)で解決しました。さらに次の条件も[一般の漸近比較と同値](lean/GeoRateUniversal.lean)です。

- 格子 $G_m=\{0,\ldots,m+1\}^{m+1}$ のうち、いくらでも大きい $m$ で以下が成り立つ。
- 各格子の2点以上の全部分集合を1回ずつ使い、選択ビットは $k=0$ に固定する。任意の $\varepsilon>0$ に対して、いくらでも大きい整数 $n$ で予算 $B=n\delta$ の正規化済み供給から $T>(1+\varepsilon)B$ となる最小超過需要をどれも実現できない。

点数を $N$ に固定する場合は、次元 $N-1$ 以下の相異なる整数座標と $2^N-N-1$ 種類の共有範囲に絞れます。4点なら11種類です。原論文の結果を使わずに Lean だけで証明した場合には、[3点以下](lean/GeoRateCriterion.lean)、[各共有範囲が固有の点を持つ場合や、一定の辺長条件を満たす森](lean/GeoRateForest.lean)などがあります。例えば $\{0,1,2\},\{0,1,3,4\},\{0,4,5\}$ では、それぞれ点 $2,3,5$ がその範囲だけに属します。

### 反例の検算

任意のカット重みに広げると、[ハミング正方形](lean/GeoRateCounter.lean)で任意の正整数 $r$ に対し、正規化後も $T=1042r$、$B+k\delta=1036r$ となるモジュラー比較が成立します。これは[ユークリッド空間には実現できない](lean/GeoFourMetric.lean)4点配置です。

```python
from arithmetic_tensor_geometry import rate_obstruction

w = (1, 1, 1, 1, 2, 2)
x = (1034, 1034, 1034, 1034, 0, 0)
t = (0, 0, 0, 0, 9, 512)
case = rate_obstruction(w, x, t, selector_bits=1, total_width=2)
assert case is not None
assert case.normalized_capacities == (1034, 1034, 1034, 1034, 517, 517)
assert case.comparison == (3, 6, 1)  # 2**3 > 6**1
assert case.minimal_demand == t
```

`rate_obstruction` は有理数で価格違反を検査し、同じ上界を破る最小超過需要を1つ返します。実際のモジュラー比較は別に示す必要があります。`None` は指定した入力で厳密な超過がない場合です。

[証明の詳細と原論文への依存箇所](lean/README.md#normalized-asymptotic-comparison-v0812) · [Python の検証](tests/test_rate_obstruction.py)

## v0.8.11　高精度下界に必要な比較条件の簡約と任意の有限点配置における供給容量の正規化

**高精度下界を導くための比較では、供給容量を分岐ごとに独立に動かす必要がありません。** 点の数は任意です。空でない有限個の分岐 $i\in I$ に共有範囲 $S_i$ と幅 $w_i>0$ を固定し、全幅を $\delta>0$、需要を $t_i$ ビット、供給容量を $x_i$ ビット、選択ビット数を $k$ とします。

$$
T(t)=\sum_i t_iw_i,\qquad B(x)=\max_i x_iw_i,\qquad
u_i(B)=\left\lfloor B/w_i\right\rfloor .
$$

例えば幅 $(2,3,5)$、供給 $(1,4,0)$ なら最大費用は $12$ です。供給を $(6,4,2)$ に増やしても最大費用は $12$ のままで、元の供給で成立したモジュラー比較はすべて成立します。したがって、比較が成立するたびに

$$
T(t)\le B(x)+k\delta+C
$$

を示すには、**予算 $B=mw_i$（$m$ は非負整数）に対する供給 $u(B)$ だけ**を調べれば十分です。[Lean で両方向を証明](lean/PrecisionBudgetNormalize.lean)しており、加算定数 $C$ は変わりません。幅ゼロの分岐には、[共通の整数上限をもう1つ](lean/PrecisionBudgetZero.lean)使えます。高精度下界の定理には各幅の正値性が必要です。

### 高精度下界のために何を証明すればよいか

[高精度下界への移行定理](lean/PrecisionBudgetTransfer.lean)では、従来のスペクトル上界、成長条件、精度条件などを保ち、任意の $\varepsilon>0$ に対して $T(t)\le (1+\varepsilon)(B(x)+k\delta)+C_\varepsilon$ を示せば十分です。$C_\varepsilon$ は $t,x,k$ に依存しない定数です。この条件は[次の検査と同値](lean/PrecisionBudgetCriterion.lean)です。

1. 任意の $\varepsilon>0$ に対し、十分大きい $n+k$ を持つすべての非負整数対 $(n,k)$ を考えます。供給は $u(n\delta)$、選択は $k$ ビットです。
2. $Q=(1+\varepsilon)(n+k)\delta$ を超え、どの正の成分からも1ビット減らすと $Q$ 以下になる需要だけを列挙します。
3. その各需要で `target S t ≤ supply S (u (n*δ)) k` が成立しないことを示します。

固定した $(\varepsilon,n,k)$ ごとの候補は有限です。すべての予算を有限回で検査できるという主張は含みません。例えば、全分岐が同じカットをまたぎ、共通の幅が $0<r\le\delta$ の場合には、[最小の加算定数](lean/GeoBudgetBridge.lean)が $r\lfloor\log_2 |I|\rfloor$ と決まります。3分岐なら $r$ です。

```python
from arithmetic_tensor_geometry import (
    budget_capacities, minimal_excess_demands, normalize_supply,
)

b = normalize_supply((2, 3, 5), (1, 4, 0))
assert b.peak == 12 and b.capacities == (6, 4, 2)
assert b.next_peak == 14
assert budget_capacities((2, 3), 3) == (1, 1)
assert sorted(minimal_excess_demands((2, 3), 3)) == [(0, 2), (1, 1), (2, 0)]
```

Python では整数と `Fraction` で正確に計算します。候補の列挙後に、モジュラー比較の可否を別途証明する必要があります。また、正規化で保存するのは最大費用です。幅と全幅がすべて1のとき、$(2,0)$ を $(2,2)$ にすると、`TargetTest` の対数和は $\log_2 5$ から $3$ に増えます。この結果だけから、任意のユークリッド4点配置での `TargetTest` は導けません。

## v0.8.10　非対称な供給容量と任意の対角線需要に対する最適評価

外周4辺の供給容量を **$01,03,12,23$ の順** で個別に指定できます。対角線 $02,13$ の需要を $a,b$、選択ビットを $k$ とします。供給には対角線の0ビット分岐を2つ含めます。

**Clifford 比較の需要 $(9,512)$ と選択1ビットを保ち、4辺の容量を変えた場合**に、全幅1あたりの最適余裕 $M$ を次のように評価しました。どちらの行でもモジュラー比較が成立します。

| 供給容量 $(d_{01},d_{03},d_{12},d_{23})$ | Lean で証明した最適余裕 |
| --- | --- |
| $(1034,1034,1034,1034)$ | [ひし形で最小](lean/GeoRmsClifford.lean)。約 $7.920904547$ |
| $(1034,1037,1036,1035)$ | [非対称な場合](lean/GeoAsymClifford.lean)に $8.665 < M < 8.671$ |

2行目では、[容量の逆二乗を重みに使う評価](lean/GeoAsymEstimate.lean)で下界を得ました。上界を与える[整数座標の4点](lean/GeoAsymWitness.lean)は順に $(90000,-4946),(0,5122473),(-90000,4946),(0,-5117527)$ です。Python の有理数区間計算では、別の平面配置を使って $8.66582 < M < 8.67006$ まで絞れました。この例の厳密な最小値は未確定です。

### 全配置をどう評価するか

各距離を4点全体のガウス平均幅 $\delta>0$ で割り、正規化した4辺を $s_i$、対角線を $u,v$ とします。最適余裕は次の最小値です。

$$
M = \min_{\text{ユークリッド4点配置}}
\left[k+\log_2\!\left(2+\sum_{i=0}^3 2^{d_i s_i}\right)-a u-b v\right].
$$

$M\ge0$ は、この需要と供給に対する価格不等式が全配置で成立するための[必要十分条件](lean/GeoAsymTarget.lean)です。全点が一致すると正規化前の両価格は0です。

- **一般の場合**　非負の需要と任意の非負整数容量について、最小値の達成を証明しました。回転と拡大縮小で配置を5次元の面に写し、格子幅 $1/n$ での最小値を $M_n$ とすると、[誤差評価](lean/GeoAsymOptimal.lean)は $0\le M_n-M\le 5(\max_i d_i+a+b)/n$ です。重複点や立体配置を含みます。
- **最小値が式で求まる場合**　例えば $d=(1,20,30,2)$ では、点を順に $0,1,1,0$ に置くと、任意の非負需要に対して $M=k+\log_2 10-a-b$ です。[対辺の容量条件と片側需要の最適性条件](lean/GeoAsymSharp.lean)も証明しました。

### Python で上下界と配置を確認する

```python
from fractions import Fraction
from arithmetic_tensor_geometry import asymmetric_target_test, gram_target_test

d = (1034, 1037, 1036, 1035)
r = asymmetric_target_test(9, 512, d, selector_bits=1)
print(r.status, r.sharp)                      # certified False
print(float(r.margin_lower), float(r.margin_upper))

pairs = ((0, 1), (0, 3), (1, 2), (2, 3), (0, 2), (1, 3))
p = gram_target_test(r.witness, [((0, 2), 9), ((1, 3), 512)],
                     zip(pairs, (*d, 0, 0)), 1, precision=96)
assert p.margin_upper < Fraction(867006, 100000)

exact = asymmetric_target_test(1, 3, (1, 20, 30, 2), selector_bits=1)
assert exact.sharp and exact.status == "certified"
```

[`asymmetric_target_test`](src/arithmetic_tensor_geometry/asymmetric_target.py) は、全配置に共通する下界と、返した配置 `witness` での上界を有理数で返します。`sharp=True` なら、その配置が最小値を達成します。`precision` は丸め精度、`max_splits` は領域を二分する回数の上限です。探索予算を固定した場合、最適値の区間幅が指定精度まで縮まる保証はありません。

`certified` は下界が0以上、`violated` は上界が負、`undecided` は符号が未確定の場合です。例えば需要 $(9,5)$、容量 $(12,18,15,19)$、選択0ビットでは、需要比に合わせたひし形の余裕は正でも、[別の平面配置](tests/test_asymmetric_search.py)では $-1/4$ 未満です。価格不等式の違反からモジュラー比較の反例を得るには、その比較が成立することも別途示す必要があります。

## v0.8.9　グラム行列と厳密な全幅を利用した4点配置の TargetTest の強化

**Clifford 比較で、すべてのユークリッド4点配置に共通する最良の余裕を求めました。** 需要価格を $T$、供給価格を $R$、4点全体のガウス平均幅を $\delta$ とします。対角線 $02,13$ にそれぞれ9ビットと512ビットを要求し、外周4辺に各1034ビット、対角線2分岐に各0ビット、選択に1ビットを用いる[モジュラー比較](lean/GeoFourCounterexample.lean)が対象です。

$$
T+b_\star\delta\le R,\qquad
b_\star=1+\log_2(4\cdot 2^{517}+2)-\sqrt{9^2+512^2}
\simeq 7.92090454696 .
$$

[この係数はこれ以上大きくできません](lean/GeoRmsClifford.lean)。点を順に $(9,0),(0,512),(-9,0),(0,-512)$ と置いた[ひし形](lean/GeoRmsRhombus.lean)で等号になります。式の $+2$ は、供給が0ビットの2分岐も指数和に1ずつ寄与するためです。

| 同じ比較での評価 | 全幅1あたりの余裕 |
| --- | --- |
| v0.8.6 の6領域による証明 | 4以上 |
| 積の制約だけで許される[非ユークリッド配置の例](lean/GeoRmsRegionGap.lean) | 5未満。グラム行列式は $-6400$ |
| v0.8.9 のユークリッド配置全体での最小値 | 約7.920904547 |

### 全幅を固定すると何が変わるか

[別のモジュラー比較](lean/GeoGramSeparation.lean)では、6組の各ペアに1ビットを要求し、各ペアの供給を8ビット、選択を1ビットとします。グラム行列の半正定値性だけを課したカット重みでは、6距離がすべて1、全幅が2のときに最小値 $1+\log_2 12$ を取ります。しかし正四面体の全幅は約1.82452です。全幅の一致まで課すと、**全配置に共通する最小値が厳密に増加する**ことを証明しました。この例の改善幅の数値は未確定です。

[`gram_weighted_target_iff`](lean/GeoGramTarget.lean) は、各モジュラー比較について、6距離から復元した7つの重みでカットごとの余裕を加重平均する条件と幾何学的な `TargetTest` の同値性を示します。[ギブス分布](lean/GeoGramSurplus.lean)がこの平均を最大化します。共有範囲が空でない場合は、任意の正の許容誤差に対して有限個の分布を選び、全幅1の全配置を覆えます。配置全体に対する確認は残ります。任意のモジュラー比較で `TargetTest` が成立するかは引き続き未解決です。

### Python で全配置の評価と等号例を照合する

```python
from arithmetic_tensor_geometry import diagonal_target_test, gram_target_test

bound = diagonal_target_test(9, 512, 1034, selector_bits=1)
print(bound.status, bound.sharp)            # certified True
print(round(float(bound.margin_lower), 9))  # 7.920904547

demand = [((0, 2), 9), ((1, 3), 512)]
sides = [(0, 1), (0, 3), (1, 2), (2, 3)]
supply = [(e, 1034) for e in sides] + [((0, 2), 0), ((1, 3), 0)]
point = gram_target_test(bound.witness, demand, supply, 1, precision=96)
assert bound.margin_lower <= point.margin_upper
assert point.margin_lower <= bound.margin_upper
```

- [`gram_target_test`](src/arithmetic_tensor_geometry/gram_target.py) は、平方距離が有理数の**指定した1配置**について任意の需要と供給を評価します。カット重みから入力した場合も、全幅は6距離から計算し直します。全幅0では価格差も0とします。
- [`diagonal_target_test`](src/arithmetic_tensor_geometry/diagonal_target.py) は、両対角線の需要、等容量の外周4辺と0ビットの2分岐という条件で**全配置**を評価します。`sharp=True` のとき `witness` が最小値を達成します。それ以外では保証された下界とひし形による上界を返します。

いずれも有理数の上下界から `certified`、`violated`、`undecided` を判定します。判定対象は指定した価格不等式です。モジュラー比較自体の成立には別の証明が必要です。[一般の係数条件と証明の詳細](lean/README.md#geometric-target-certificates-v089)も参照してください。

## v0.8.8　グラム行列とガウス平均幅による4点配置の全幅の厳密評価

**ユークリッド空間で実現できる6距離から、4点全体の幅を一意に計算できます。** 例えば一辺1の正四面体では、同じ6距離を与えるカット重みの全幅は $[3/2,2]$ の範囲を動きます。そのうち幾何学的に正しい値は
$3\arccos(-1/3)/\pi \simeq 1.824520343908178$ です。[Lean で両端との厳密な不等式も証明しました](lean/GeoGaussExample.lean)。

標準ガウスベクトルを $Z$ とし、2点の幅がその距離になるよう正規化します。四面体では、辺 $ij$ に接する2面の**外向き法線のなす角**を $\theta_{ij}$ とすると、全幅は次の式になります。

$$
\Delta=\sqrt{2\pi}\,\mathbb E\max_i\langle Z,p_i\rangle
=\frac{1}{2\pi}\sum_{i<j}D_{ij}\theta_{ij}.
$$

[各角度](lean/GeoGaussEdges.lean)は辺方向の成分を取り除いた2本のベクトルのグラム行列から求めます。平面上では凸包の半周長、直線上では両端の距離、全点が重なれば0です。[一般定理](lean/GeoGaussWidth.lean)は頂点の重複を含み、周囲の空間の次元に依存しません。

```python
from arithmetic_tensor_geometry import four_site_gram_exact, four_cut_gram_exact

r = four_site_gram_exact([1] * 6)
print(r.cut_width_interval)                # (3/2, 2)
print(r.gaussian_width)                    # 3*acos(-1/3)/pi
lo, hi = r.gaussian_width_bounds(bits=80)
assert hi - lo <= 2**-80

p = four_cut_gram_exact(r.geometric_cut_masses)
assert p.matches_gaussian_width is True
q = four_cut_gram_exact(r.cut_masses(2))
assert q.realizable and q.matches_gaussian_width is False
```

- `gaussian_width` は厳密な SymPy 式を返します。実現不能な距離には `None` を返します。
- `gaussian_width_bounds(bits)` は平方距離がすべて有理数の場合に、幅が $2^{-\mathrm{bits}}$ 以下の有理数区間を返します。
- `geometric_cut_masses` は全幅から7つの無向カット重みを復元します。`matches_gaussian_width` は入力したカット重みとの整合性を判定します。重みを入力していない場合や一致を確定できない場合は `None` です。

[`gram_distance_target_iff`](lean/GeoGaussTarget.lean) で、幾何学的な `TargetTest` を、グラム行列が半正定値となる距離表上の価格不等式に帰着しました。全共有範囲の価格を距離だけで表せます。任意のモジュラー比較に対する価格不等式の証明は引き続き課題です。[証明の流れと有理数区間の計算法](lean/README.md#four-site-gaussian-width-v088)も参照してください。

## v0.8.7　グラム行列の半正定値性を利用したユークリッド4点配置の実現可能性判定

**6つの距離から、配置できるか、最低何次元が必要かを判定できます。** 配置できる場合は座標を、できない場合は反証に使える4つの重みを返します。頂点の重複も許します。

対称で対角成分がゼロの非負の距離表 $D$ に対し、点0を原点にして次の行列を作ります。

$$
G_{ij}=\frac{D_{0i}^2+D_{0j}^2-D_{ij}^2}{2},\qquad i,j\in\{1,2,3\}.
$$

[`realizable_iff_rank`](lean/GeoGramRealize.lean) で、$\mathbb R^n$ に実現できることと、$G$ が半正定値かつ $\operatorname{rank}G\le n$ であることの同値性を証明しました。[三角不等式が成立する場合](lean/GeoGramMetric.lean)は、行列式の符号だけで判定できます。任意の入力では行列式が正でも実現不能な場合があるため、Python ではグラム分解を使います。

| 4点の距離 | $\det G$ | 最小次元 |
| --- | ---: | --- |
| 3本の枝が各1の星形 | $-4$ | 実現不能 |
| Hamming 正方形 | $-16$ | 実現不能 |
| 単位正方形 | $0$ | 2 |
| 一辺1の正四面体 | $1/2$ | 3 |

[星形の例](lean/GeoGramExamples.lean)は v0.8.6 の積の制約を満たしますが、中心から3点までの距離を1、3点間の距離をすべて2とするユークリッド配置は存在しません。

### Python での厳密判定

```python
from arithmetic_tensor_geometry import four_site_gram_exact, four_cut_gram_exact

# 距離の順は 01, 02, 03, 12, 13, 23。ここでは距離の2乗を渡す
square = four_site_gram_exact([1, 2, 1, 1, 2, 1], squared=True)
print(square.dimension, square.planar, square.determinant)  # 2 True 0
print(square.coordinates)  # ((0, 0), (1, 0), (1, 1), (0, 1))

# カット重みの順は 0, 1, 2, 3, 01, 02, 03
star = four_cut_gram_exact([1, 1, 1, 0, 0, 0, 0])
print(star.realizable, star.determinant)  # False -4
print(star.obstruction)                   # (-1/3, -1/3, -1/3, 1)
print(star.obstruction_energy)            # 2/3
```

[`four_site_gram_exact`](src/arithmetic_tensor_geometry/gram.py) は4×4の距離表も受け付けます。浮動小数点数は格納された値をそのまま有理数に変換します。平面上にあるかを判定する際は、整数の平方距離や `sympy.sqrt(2)` などの厳密な値を推奨します。反証ベクトル $w$ は $\sum_i w_i=0$ かつ $\sum_{i,j}w_iw_jD_{ij}^2>0$ を満たします。[この判定は基準点の選択に依存しません](lean/GeoGramNegative.lean)。

### 6距離と4点全体の幅

6距離が決まれば、3点以下の共有範囲の幅はすべて決まります。4点全体の幅 $\delta$ について、同じ距離を与える非負カット重みが存在する[必要十分条件](lean/GeoGramInterval.lean)は次の通りです。

$$
\max_{\text{4通りの三角形}}\frac{\text{周長}}2
\le \delta \le
\min_{\text{3通りの4点巡回路}}\frac{\text{周長}}2 .
$$

例えば6距離がすべて1なら、カット重みの全幅は [`3/2` から `2` まで](lean/GeoGramAmbiguity.lean) の任意の値を取れます。一方、[ユークリッド配置から得られる全幅は一意](lean/GeoGramScale.lean)です。`cut_width_interval` で許容区間を取得し、`cut_masses(width)` で指定した全幅に対応する7重みを復元できます。平面に配置できる場合は `planar_width` で凸包の半周長も計算できます。

[`gram_target_iff`](lean/GeoGramFull.lean) は、距離の実現可能性と幾何学的な全幅の一致を条件に、4点の `TargetTest` を3次元の配置に帰着します。あらゆるモジュラー比較について価格不等式を証明する課題は残ります。

## v0.8.6　ユークリッド距離の制約を利用した同時カット評価の強化

**実内積空間の任意の4点配置で、Clifford 比較の需要価格 $T$ と供給価格 $R$ が $T+4\delta\le R$ を満たすことを証明しました。** $\delta$ は4点全体の幅です。v0.8.5 で全カット重みに共通する分布を選べなかった例を、ここでは6領域に分け、2種類の分布で評価します。

### 距離からカット重みを制限する

向きが逆のカットをまとめ、1対3カットの重みの合計を $s$、2対2カットの重みを $a,b,c$ とします。$c$ を最小に選ぶと、ユークリッド距離は次の条件を満たします。

$$
8(a-c)(b-c)\le (s+4c)^2.
$$

[差を表す恒等式](lean/GeoRegionDistance.lean)では、右辺と左辺の差が、向かい合う2組の点の中点間距離の2乗の4倍と、トレミーの不等式の余裕の2倍の和になります。$a\ge b\ge c$ のときは $2\sqrt{2}(b-c)\le s+4c$ となり、[単位正方形で等号が成立](lean/GeoRegionSquare.lean)します。Hamming 正方形の重み $(s,a,b,c)=(0,1,1,0)$ は条件を満たしません。

$a+b>2c$ なら $r=(b-c)/(a+b-2c)$ を使い、区間 $[0,1]$ を分割します。3通りの最小カットと各区間の組ごとに、供給分岐の分布を選びます。重みが同じ場合や全幅がゼロの場合も含め、[各領域で最大15本の不等式](lean/GeoRegionVertices.lean)を確認すれば、[全配置に共通する余裕](lean/GeoRegionTarget.lean)を保証できます。

### 同じ比較を二つの方法で判定する

```python
from arithmetic_tensor_geometry import euclidean_cut_test, joint_cut_test

edges = [(0, 2), (1, 3), (0, 1), (2, 3), (0, 3), (1, 2)]
demand = list(zip(edges, [9, 512, 0, 0, 0, 0]))
supply = list(zip(edges, [0, 0, 1034, 1034, 1034, 1034]))

print(joint_cut_test(demand, supply, 1).status)  # violated
result = euclidean_cut_test(demand, supply, 1)
print(result.status, len(result.cells))          # certified 6
print(round(float(result.margin_lower), 3))      # 4.272

# 探索を使わずに同じ分布を再検証する
witnesses = [cell.probabilities for cell in result.cells]
replay = euclidean_cut_test(demand, supply, 1, probabilities=witnesses)
assert replay.margin_lower == result.margin_lower
```

[Lean の証明](lean/GeoRegionExample.lean)は外周の向かい合う2辺に各 $59/240$、残る2辺に各 $61/240$ を割り当て、必要に応じてこの配分を入れ替えます。[Python](src/arithmetic_tensor_geometry/euclidean.py) は分布を数値探索し、有理数の下限で判定します。約4.272は今回得た保証値で、最適性は未証明です。`subdivisions` の既定値は2、`precision` は64です。

`certified` は、指定した需要と供給の価格不等式が全ユークリッド配置で成立することを示します。`undecided` の場合、反例の有無は確定しません。積の制約だけでは、[ユークリッド空間で実現できない星形の距離](lean/GeoRegionLimit.lean)も残ります。モジュラー比較の成立は別に確認する必要があります。任意の共有範囲の全比較について `TargetTest` を示す問題は引き続き未解決です。

## v0.8.5　4点配置における複数の交差カットの同時評価と TargetTest の一般化

**4種類の1対3カットと3種類の2対2カットを、供給分岐に対する一つの確率分布で同時に評価します。** 需要と供給を固定すると、すべての非負カット重みで需要価格 $T$ が供給価格 $R$ 以下になるための必要十分条件は、次の7本の不等式をすべて満たす分布 $p$ が存在することです。

$$
H_2(p)+k+\sum_{i:\,j\text{ が }S_i\text{ を分ける}}p_i x_i
\ \ge\ \sum_{a:\,j\text{ が }T_a\text{ を分ける}} t_a
\qquad (j=0,1,2,3,01,02,03).
$$

$T_a,t_a$ は需要の共有範囲とビット数、$S_i,x_i$ は供給分岐の共有範囲とビット数、$k$ は選択ビット数、$H_2$ はビット単位のエントロピーです。例えば $01$ は $01\mid23$ を表します。共有範囲がカットの両側に点を持つときだけ、そのビット数を計上します。

[`four_joint_target_iff`](lean/GeoJointTarget.lean) は、この条件を成立するすべてのモジュラー比較に課すと、任意の非負カット重みに対する `TargetTest` と同値になることを示します。分布は比較ごとに選べます。全幅を $\delta$ とすると、7本の左辺と右辺の差の最小値 $b$ から $T+b\delta\le R$ が得られます。これは実内積空間の4点配置にも適用できます。

### 外周4辺と両対角線のすべてを使う例

3×4 の長方形で、両対角線に各8ビット、外周4辺に各1ビットを要求します。6本の供給分岐は各21ビット、選択は1ビットです。[この比較の成立](lean/GeoJointNetwork.lean)も Lean で証明しました。$\delta=7$、$T=94$、$R=7+7\log_2 74752\approx120.329$ です。

| 評価方法 | 結果 |
| --- | --- |
| v0.8.4 の対角線への配分 | 最小の上界でも約121.612となり、$R$ を超える |
| v0.8.5 で6分岐を均等に配分 | $01\mid23$ の条件を満たさない |
| 対角線に各 $1/4$、外周に各 $1/8$ | 全7カットで $b\ge 5/4$ を保証 |
| 対角線に各 $8/21$、外周に各 $5/84$ | **最良の一様な余裕は $b\approx3.529954$** |

[従来の配分との比較](lean/GeoJointExample.lean)と[最良値の証明](lean/GeoJointSharp.lean)を確認できます。最良値は同じ需要と供給を固定して全カット重みに対して保証できる値です。

```python
from fractions import Fraction
from arithmetic_tensor_geometry import joint_cut_test

edges = [(0, 2), (1, 3), (0, 1), (2, 3), (0, 3), (1, 2)]
demand = list(zip(edges, [8, 8, 1, 1, 1, 1]))
supply = [(edge, 21) for edge in edges]
p = [Fraction(8, 21)] * 2 + [Fraction(5, 84)] * 4
result = joint_cut_test(demand, supply, 1, probabilities=p)
print(result.status, round(float(result.margin_lower), 6))  # certified 3.529954
```

`probabilities` を省くと分布も探索します。`cut_weights` は上記の7方向の順です。判定には有理数の下限と上限を使います。`certified` は全カット重みで成立、`violated` は破れるカット重みを発見、`undecided` は上下限から符号を確定できない場合です。Python は指定した価格不等式を調べます。モジュラー比較の成立は別に確認する必要があります。

### 一般化の範囲

モジュラー比較が成立すれば、4種類の1対3カットと任意の1種類の2対2カットに共通する分布は[必ず存在します](lean/GeoJointFaces.lean)。3通りの分布を混ぜた後は、[2対2の3本だけを調べれば十分](lean/GeoJointCombine.lean)です。条件を満たせない場合にも、各カットの不足分にその重みを掛けた補正が得られます。

また、点の番号を付け替えて、共有範囲が $\{0,1,2\}$ の部分集合、$\{1,2,3\}$、全体、または単点に限られる場合は、任意の非負カット重みに対して [`TargetTest` を証明](lean/GeoJointTriangle.lean)しました。

一方、v0.8.2 の Hamming 正方形では、3通りの個別評価が成立しても共通の分布が存在しません。この反例はユークリッド配置では実現できません。任意のユークリッド4点配置と任意の共有範囲での係数1の一般証明は未解決です。

## v0.8.4　両対角線の需要を含む4点配置における TargetTest の精密評価

**2本の対角線を同時に使える範囲で、係数1の `TargetTest` を証明しました。** 需要側の共有ラベル積を供給側の直和から得られるとき、需要価格 $T$ と供給価格 $R$ は次の条件で $T\le R$ を満たします。

| 配置 | 需要側 | 正のビット数を持つ供給分岐 |
|---|---|---|
| [任意の4点](lean/GeoDualTrim.lean) | 各共有範囲が $02$ または $13$ の部分集合 | 2点共有は $02,13$ のみ。3点・全点共有も可 |
| [線分 $02$ と $13$ が交わる4点](lean/GeoDualMatch.lean) | 任意 | 2点共有は $02,13$ のみ。3点・全点共有も可 |

同一の共有範囲の族で `TargetTest` を使う場合は、表の両側の条件をすべての共有範囲が満たすように選びます。2行目では両対角線に加え、すべての3点共有と全点共有を同時に使えます。

### 供給側にも外周の辺がある場合

対角線の交差による補正を $02$ に $z$、$13$ に $1-z$ の割合で配分します。需要側の負荷を $L_{02},L_{13}$、交差の補正係数を $g$ とします。定義は下の v0.8.3 にあります。組み替え後の幅で各供給分岐の価格を計算し直した値を $R_z$ とすると、対角線が交わる場合に

$$
T \le U(z)= R_z + g\bigl(zL_{02}+(1-z)L_{13}\bigr),\qquad 0\le z\le 1
$$

が成り立ちます。[最適な配分](lean/GeoDualCertificate.lean) での上界は v0.8.3 の加算型上界以下です。$U(z)\le R$ を満たす配分が一つでもあれば、その需要と供給で係数1の評価が成立します。三角形の内部に1点がある場合などにも、[全体幅を調整した一般式](lean/GeoDualGeneral.lean) が使えます。

### 3×4 の長方形での検証

各対角線に7ビットを要求し、供給分岐を各対角線に21ビット、辺 $01,03$ に各7ビット、選択用を1ビットとします。[実際にモジュラー比較が成立すること](lean/GeoDualNetwork.lean) と、[等分が最適であること](lean/GeoDualExample.lean) を Lean で証明しました。需要価格は $70$、元の供給価格は約 $119.004$ です。

| 評価方法 | 需要価格の上界 | 上界が元の供給価格以下か |
|---|---:|---|
| v0.8.3 の加算型評価 | 133.004 | いいえ |
| v0.8.4 で片方にすべて配分 | 126.164 | いいえ |
| v0.8.4 で半分ずつ配分 | **112.030** | **はい** |

```python
from arithmetic_tensor_geometry import optimize_four_site_quote_exact

points = [(0, 0), (3, 0), (3, 4), (0, 4)]
demand = [((0, 2), 7), ((1, 3), 7)]
supply = [((0, 2), 21), ((1, 3), 21), ((0, 1), 7), ((0, 3), 7)]
q = optimize_four_site_quote_exact(points, demand, supply, selector_bits=1)
print(q.diagonals, q.optimal_interval)  # ((0, 2), (1, 3)) (1/2, 1/2)
print(q.demand, q.mass_ratio)           # 70 4108/8195
```

`mass_ratio` は全体幅 $\delta>0$ のとき $2^{(U-R)/\delta}$ です。1以下なら係数1を保証できます。1を超えた場合は、この判定だけでは結論が出ません。Python は価格を計算し、モジュラー比較の成立は前提とします。外周4辺を含む任意の共有範囲での `TargetTest` の一般証明は残っています。

[証明と計算式](lean/README.md#two-diagonal-demand-and-supply-prices-v084) · [Python 実装](src/arithmetic_tensor_geometry/dual.py) · [検証例](tests/test_dual_quote.py)

## v0.8.3　4点配置におけるユークリッド距離の制約と交差カットの評価

**実内積空間の任意の4点で、需要価格 $T$ と供給価格 $R$ の間に $T\le\sqrt{2}\,R$ が成り立つことを [Lean で証明しました](lean/GeoQuadHilbert.lean)。** 前提は需要側の共有ラベル積を供給側の直和から得られることです。両側の共有範囲は自由で、点の重複も許します。価格の定義は下の v0.8.2 にあります。

4点を2組に分ける3通りについて、2組の距離の和を小さい順に $A\le B\le C$ とします。[四辺形の恒等式とトレミーの不等式](lean/GeoQuadDistance.lean) から

$$
C^2\le A^2+B^2,\qquad C\le\sqrt{2}\,B
$$

を得ます。この制約を使い、2対2カットを高々1種類に絞った [木の幅](lean/GeoQuadTree.lean) を構成しました。全体の幅を保ち、すべての部分集合の幅を元の $1/\sqrt{2}$ 以上、元の幅以下に保てます。[正方形ではこの木による近似に $\sqrt{2}$ が必要](lean/GeoQuadSharp.lean) です。任意の配置と共有範囲で係数1の `TargetTest` が成立するかは未解決です。

v0.8.2 のハミング正方形で価格が逆転した例についても、同じ需要と供給を任意の実内積空間の4点に置くと、選択用ビットを加える前の供給価格 $R_0$ だけで [$1034T\le1025R_0$](lean/GeoQuadClifford.lean) が成り立ちます。

### 対角線の交差による補正

線分 $02$ と $13$ が交わるとき、[全体の幅は外周の長さの半分](lean/GeoQuadConvex.lean) です。対角線 $D$ ごとに、その2点だけで共有する需要ビット数と、その2点を含む3点共有の需要ビット数の半分を足して $L_D$ とします。全点共有は加えません。$d_{ij}$ を2点間の距離とすると、[交差による加算項](lean/GeoQuadCrossing.lean) は次のように評価できます。

$$
T\le R+
\bigl(d_{02}+d_{13}-\max\{d_{01}+d_{23},d_{03}+d_{12}\}\bigr)
\min\{L_{02},L_{13}\}.
$$

したがって、片方の対角線の両端を一緒に使う需要が全点共有に限られていれば **$T\le R$** です。もう片方の対角線、その対角線を含む3点共有、外周の4辺を自由に組み合わせられます。供給側には制限がありません。同じ条件を満たす共有範囲の族について、[`TargetTest` と高精度誤差下の漸近下界](lean/GeoQuadBoundary.lean) も証明しました。

### 平面での厳密計算

`four_site_bound_exact` は4点の平面座標から配置ごとの係数、カットの重み、各部分集合に対する木の幅を計算します。`crossing_penalty` は最小の2対2カット重みが0のときに使えます。点番号は入力順です。

```python
from arithmetic_tensor_geometry import four_site_bound_exact

q = four_site_bound_exact([(0, 0), (3, 0), (3, 4), (0, 4)])
print(q.opposite_sums, q.factor)              # (6, 8, 10) 5/4
print(q.scale, q.tree_width([0, 2]))         # 7 4
print(q.crossing_penalty([([0, 2], 9)]))    # 0
print(q.crossing_penalty([([0, 2], 9), ([1, 2, 3], 3)]))  # 3
```

[証明と係数の計算式](lean/README.md#euclidean-four-site-prices-and-crossing-cuts-v083) · [Python の回帰テスト](tests/test_four_euclidean.py)

## v0.8.2　4点配置における TargetTest の成立条件と反例

**4点では、どの2対2カットを同時に使うかが重要です。** 1対3の4方向に2対2を1方向加えても、任意の共有範囲に対して `TargetTest` が成立します。一方、2対2の2方向に重みを置いたハミング正方形では、[実際にモジュラー比較が成立する反例](lean/GeoFourCounterexample.lean) を Lean で証明しました。

全体の幅を $\delta=\Delta(\{0,1,2,3\})$ とします。$\delta>0$ のとき、`TargetTest` は共有ラベル積を直和から得られるなら次の価格不等式が成り立つ、という主張です。$t_i$ は需要ビット数、$x_i$ は供給分岐のビット数、$k$ は全点で読む選択用のビット数です。

$$
\underbrace{\sum_i t_i\Delta(S_i)}_{T}
\le
\underbrace{\delta\log_2\!\left(\sum_i 2^{x_i\Delta(S_i)/\delta}\right)+k\delta}_{R}.
$$

| 条件 | Lean で証明した結果 |
| --- | --- |
| 正の重みを持つ2対2カットは、左右の交換を除いて高々1種類 | [任意の共有範囲で $T\le R$](lean/GeoFourTarget.lean) |
| 正のビット数を持つ供給分岐に2点だけの共有がない | [7方向すべてを許して $T\le R$](lean/GeoFourTarget.lean)。需要側には2点共有も使えます |
| 任意の非負カット重みと任意の共有範囲 | [常に $T\le 2R$](lean/GeoFourApprox.lean)。係数2の最適性は未確定です |

全体の幅がゼロの場合は両価格ともゼロです。共有範囲の族に2点集合が含まれなければ、`four_target_no_pair` がそのまま使えます。

### 2対2を加えると排除できる比較

[6辺の例](lean/GeoFourExample.lean) では、各辺の需要を4ビット、辺 $01,23$ の供給を各24ビット、残り4辺の供給を各16ビットとし、$k=0$ とします。1対3だけなら、どんな重みでも価格不等式を満たします。そこに $01\mid23$ を加え、5方向の重みをすべて1にすると、需要は64、供給は $48+5\log_2 6<64$ となり、比較を排除できます。

### 任意のカット重みへの拡張が破れる例

[ハミング正方形](lean/GeoFourGap.lean) では $01\mid23$ と $03\mid12$ に重み1を置きます。4辺の幅は1、両対角線の幅は2です。需要は対角線 $02$ に9ビット、$13$ に512ビット、供給は各辺に1034ビット、両対角線に0ビット、$k=1$ とします。

$$
T=1042,\qquad R=2\log_2(4\cdot 2^{517}+2)+2<1042.
$$

それでも、[符号付き置換行列の反交換関係](lean/GeoFourClifford.lean) を使うと、十分大きな各テンソル冪で、供給側の直和コピーは1つで足り、誤差はゼロです。したがってこの例では、指定スケール $\delta=2$ の平坦評価も存在しません。

**実内積空間への適用**　この正方形の距離は [実内積空間で実現できません](lean/GeoFourMetric.lean)。[実内積空間の4点](lean/GeoFourHilbert.lean) では、上記の供給側の条件のもとで係数1、一般に係数2を証明しました。一般の係数は [v0.8.3](lean/GeoQuadHilbert.lean) で $\sqrt{2}$ に改善しました。

[証明の構成と有限精度の条件](lean/README.md#four-site-target-prices-and-a-crossing-counterexample-v082) · [独立した回帰テスト](tests/test_four_target.py)

## v0.8.1　混合算術誤差を含む分割ランク下界

**係数の高さを制限すると、2種類の誤差を同時に許しても、4点の分割に必要な項数を下から評価できます。** 例えば、辺の次元が $4,2,4$ の経路の10乗では、高さ0・精度41ビットなら [少なくとも34項](lean/PartitionMixedPath.lean) が必要です。

### 誤差と係数の条件

有理数上で、4点のテンソル $X$ を、項ごとに異なるカットを選べる分割和 $Y$ で近似します。全成分で次の [混合誤差条件](lean/ModOrder.lean) を課します。

$$
X(x)=Y(x)+2^q Z(x)+E(x),\qquad Z(x)\in\mathbb Z,\quad |E(x)|\le 2^{-q}.
$$

[係数の高さ](lean/PartitionBounded.lean) は、1対3なら1点側、2対2なら点0を含む側の因子 $f$ に課します。どの成分も $|f|\le 2^h$ かつ $2^h f\in\mathbb Z$ とし、反対側は任意の有理数を許します。この条件を満たす [最小項数](lean/PartitionMixedRank.lean) を $R_{h,q}(X)$ とします。

### 対角成分から得られる保証

各点で局所座標を選んでサイズ $2^p$ の単位対角テンソルを取り出せるなら、[主定理](lean/PartitionMixed.lean) により

$$
q>4p\quad\Longrightarrow\quad
R_{h,q}(X)\ge \left\lceil\frac{2^p}{2h+3p+1}\right\rceil.
$$

共有ビット数の最小カットが $m$ の共有ラベル積を $n$ 乗した場合、$p\le\lceil nm/3\rceil$ なら [常にこの対角部分を構成できます](lean/PartitionMixedTarget.lean)。具体的な割り当てでさらに多くのビットを確保できれば、その分も使えます。経路の例では $p=n$ です。高さ $h=Kn$ で $K$ を固定し、各 $n$ で $q>4n$ を満たすと、$R_{h,q}$ は $2^n/((2K+3)n+1)$ 以上、$2^n$ 以下です。

**高さ制限が重要な理由**　[制限を外した構成](lean/PartitionUnbounded.lean) では、任意サイズの単位対角テンソルを任意の精度で1項に近似できます。添字を $a,b,c,d$ とすると、その1項は $2^{qa}\,\mathbf{1}_{b=c=d}\,2^{-qd}$ です。$a>d$ のずれを $2^q$ の整数倍、$a<d$ のずれを絶対値 $2^{-q}$ 以下の誤差が吸収します。

### Pythonでの計算

```python
from arithmetic_tensor_geometry import SharedIndex, SharedProduct

path = SharedProduct([(0, 0), (1, 0), (1, 1), (0, 1)], [
    SharedIndex((0, 1), 4), SharedIndex((1, 2), 2), SharedIndex((2, 3), 4),
]).power(10)
print(path.mixed_partition_lower_bound(height=0, precision=41))   # 34
print(path.mixed_partition_lower_bound(height=0, precision=40))   # 19
print(path.mixed_partition_lower_bound(height=10, precision=41))  # 21
```

[計算メソッド](src/arithmetic_tensor_geometry/product.py) は4点の `SharedProduct` と `ExactSharedProduct` に対応します。各ラベルから使える二進の桁を数え、貪欲に割り当てたビット数を精度条件に合わせて切り詰めます。精度40では9ビットまで使えます。精度0では零テンソルで近似できるので0を返します。返り値は必要項数の下界であり、提示された個別の分解の誤差や係数を検査する機能は含みません。

[証明の構成](lean/README.md#mixed-arithmetic-errors-in-partition-rank-v081) ・ [有理数による独立検算](tests/test_mixed_partition.py)

## v0.8.0　4点配置における2対2カットと分割ランク下界

**4点を経路状につなぎ、辺ごとに順に $4,2,4$ 通りの値を共有すると、分割ランクは $2$、スライスランクは $4$ です。** [Lean の経路例](lean/PartitionPath.lean) は、任意の $n$ 乗でもそれぞれ $2^n$ と $4^n$ になることを証明します。中央の辺だけを横切る $01\mid23$ では、中央の値を固定するだけで左右が分離します。

```python
from arithmetic_tensor_geometry import SharedIndex, SharedProduct

path = SharedProduct([(0, 0), (1, 0), (1, 1), (0, 1)], [
    SharedIndex((0, 1), 4), SharedIndex((1, 2), 2), SharedIndex((2, 3), 4),
])
print([path.cut_rank([i]) for i in range(4)])                # [4, 8, 8, 4]
print([path.cut_rank([0, i]) for i in (1, 2, 3)])            # [2, 32, 16]
print(path.partition_rank_bounds())                         # (2, 2)
print(path.power(10).partition_rank_bounds())               # (1024, 1024)
```

### 項ごとに異なるカットを許す

[分割ランク](lean/PartitionBase.lean) $\operatorname{prank}(X)$ は次の分解に必要な項数 $r$ の最小値です。各 $L_j$ は空集合でも全体でもない集合です。

$$
X(x)=\sum_{j=1}^r f_j(x_{L_j})g_j(x_{L_j^c}).
$$

左右を入れ替えると、[全7通り](lean/PartitionFour.lean) は1対3の4通りと、2対2の $01\mid23,02\mid13,03\mid12$ です。スライスランクでは1対3だけを許します。対して `cut_rank(left)` は [一つのカットに固定した行列ランク](lean/PartitionFixed.lean) です。例えば $X_{abcd}=\mathbf{1}_{a=b}\mathbf{1}_{c=d}$ は $01\mid23$ の1項で書けますが、各軸の次元を $d_0$ とすると $02\mid13$ の行列ランクは $d_0^2$ になります。

### 共有ラベル積の上下界

共有範囲 $S_j$ のラベルが $t_j$ ビットの積を $Y$ とし、各カットをまたぐビット数の最小値を $m$ とします。[定理 `target_bounds`](lean/PartitionTarget.lean) は、有理数上で任意の $n\ge 0$ に対し次を示します。

$$
2^{\lceil nm/3\rceil}\ \le\ \operatorname{prank}(Y^{\otimes n})\ \le\ 2^{nm}.
$$

下界には、[任意の体でサイズ $d$ の対角テンソルの分割ランクが $d$ になること](lean/PartitionDiagonal.lean) を使います。1ビットを全点で一致させるには、連結な共有範囲を最大3つ選べば十分です。使用済みのビットを除きながらこの操作を繰り返すと、[少なくとも $\lceil nm/3\rceil$ ビット](lean/PartitionGreedy.lean) を確保できます。よりよい割り当てで $p$ ビットを確保できれば下界は $2^p$ に上がります。

`SharedProduct` と `ExactSharedProduct` の [`partition_rank_bounds()`](src/arithmetic_tensor_geometry/product.py) は、4点の積に対して密な配列を作らずに整数の組（下界、上界）を返します。下界の探索では各ラベルの次元を個別に2の冪へ切り下げ、上界では元の次元を使います。貪欲に割り当てるため、上下界が離れている場合は正確なランクが未確定です。

v0.8.0 の対象は誤差のない分解です。高さ制限のもとで混合誤差を許す下界は [v0.8.1](lean/PartitionMixed.lean) で証明しました。[v0.8.2](lean/GeoFourCounterexample.lean) では、4点の一部のカット重みで指定スケールの平坦評価が存在しないことを証明しました。

[証明の構成](lean/README.md#four-site-partition-rank-v080) ・ [独立検算](tests/test_four_partition.py)

## v0.7.7　3点配置における全共有範囲に共通する平坦評価

**1〜3点の配置を固定すると、一つの評価関数 $H$ が、すべての有限な共有範囲の族に対して同時に使えます。** [`three_common_flat`](lean/GeoThreeFlat.lean) は、v0.7.6 で族ごとに得た存在定理を次の形に強めます。$\delta=\Delta(V)$ を全体の幅とします。

$$
\exists H\;\forall S\;\exists F_S:\mathrm{Flat}(S,\Delta,\delta),\qquad
F_S.H=H\quad\land\quad F_S.\mathrm{scale}=\delta .
$$

[`threeFlat_same`](lean/GeoThreeFlat.lean) は、異なる分岐数や共有範囲を渡しても、すべての入力テンソル上で評価関数が一致することを証明します。共有範囲は重複しても空でも構いません。供給には少なくとも1分岐が必要です。

### 共通評価の構成

[共有ラベルの積と直和に指定した価格](lean/GeoCommon.lean) を $p(Y)$ と書きます。任意の基底付き二進有理テンソル $X$ に対して、$X$ から得られるすべての積・直和を調べ、次の最小評価を取ります。$\leq$ はモジュラー比較です。

$$
H_-(X)=\sup\bigl(\{0\}\cup\{p(Y)\mid Y\leq X\}\bigr),\qquad
H_+(X)=\inf\{p(Y)\mid X\leq Y\}.
$$

[任意の $X$ を供給テンソルから作れること](lean/GeoSupplyCover.lean) により、この上下限は有限です。[両端の評価](lean/GeoCommonOrder.lean) はともに共通の価格条件を満たします。ある $X$ を一つ固定すると、非負の単調な共通評価がその点で取り得る値は閉区間 $[H_-(X),H_+(X)]$ [全体にわたります](lean/GeoCommonBounds.lean)。総幅がゼロのときはすべての評価が定数ゼロに一致します。

[実内積空間の評価 `hilbertFlatValue`](lean/GeoCommonHilbert.lean) は $H_-$ を採用しています。点間距離がすべて等しい配置では、異なる次元の空間でも同じ関数になります。上限・下限による構成は Lean の非計算的な定義です。一般の入力でこれらの値を計算するアルゴリズムは含みません。

### 一つの評価を3通りの入力に適用する例

[辺長 $3,3,2$ の二等辺三角形](lean/GeoCommonExample.lean) では $\delta=4$ です。同じ $H_-$ から次の値が得られます。

| 入力 | 計算 | 評価 |
| --- | --- | ---: |
| 3辺でそれぞれ5ビット共有する積 | $5(3+3+2)$ | 40 |
| 長い2辺の各4ビットの直和と追加セレクタ1ビット | $4\log_2(8+8)+4$ | 20 |
| 共有範囲が空の4分岐の直和、追加セレクタなし | $4\log_2 4$ | 8 |

最後の例では、各分岐のラベルを読む点がなくても、どの分岐を選んだかは全点で共有されます。

[証明と利用例](lean/README.md#simultaneous-flat-evaluations-v077) ・ [有限例による独立検算](tests/test_three_flat.py)

## v0.7.6　任意の3点配置における SupplyTest

**3点以下の任意の配置で、供給テンソル同士のモジュラー比較が成立すれば、供給価格も同じ順序になります。** [`three_supply`](lean/GeoThreeSupply.lean) は任意の非負カット重みで `SupplyTest` を証明します。さらに `three_supply_quote` では左右の分岐数、共有範囲、ビット数、追加セレクタをそれぞれ独立に選べます。空の共有範囲や重複するラベルも扱えます。

全体の幅を $\delta=\Delta(V)>0$ とし、共有範囲 $T_a$ で $t_a$ ビットを使う各分岐の直和に、全点で共有する $j$ ビットのセレクタを加えます。この供給の価格を

$$
Q(T,t,j)=\delta\log_2\!\left(\sum_a 2^{t_a\Delta(T_a)/\delta}\right)+j\delta
$$

と書くと、今回の定理は

$$
\operatorname{supply}(T,t,j)\leq\operatorname{supply}(S,x,k)
\quad\Longrightarrow\quad Q(T,t,j)\leq Q(S,x,k)
$$

です。全体の幅がゼロなら両方の価格がゼロです。v0.7.5 の `TargetTest` と合わせると、**共有範囲の族を一つ固定するごとに、スケール $\delta$ の平坦評価 `Flat` が存在します**。[実内積空間への適用](lean/GeoSupplyPlacement.lean) は、各共有範囲が非空なら点の一致も許します。

### 直和同士の比較を排除する例

三角形の辺を $(01,12,20)$ の順に取ります。左側は各辺4ビットと追加セレクタ10ビット、右側は各辺16・16・24ビットと追加セレクタ0ビットです。[この比較](lean/GeoSupplyExample.lean) はすべての直線配置と単位正三角形で価格条件を満たします。

辺長を順に $3,3,2$ とすると $\delta=4$ です。価格を $2^{Q/\delta}$ に変換すると、大小関係を整数で比較できます。

| 供給 | 変換後の値 |
| --- | ---: |
| 左側 | $2^{10}(2^3+2^3+2^2)=20{,}480$ |
| 右側 | $2^{12}+2^{12}+2^{12}=12{,}288$ |

左側が右側を上回るので、モジュラー比較は成立しません。

### 証明の要点

左側の $n$ 乗を分岐ごとの出現回数で分類します。分岐数が $p$ なら分類数は高々 $(n+1)^p$ です。[セレクタの全列を共有タグに含める](lean/GeoSelectorTag.lean) ことで、分類数の上限をセレクタのビット数に依存せずに抑えます。[重みの総和が最大の分類](lean/GeoDominantMenu.lean) から共有ラベルの積を取り出し、[局所写像の高さと誤差精度を保ったまま](lean/GeoSiteSelect.lean) v0.7.5 の有限段階の下界を適用します。

**v0.7.6 からの進展**　3点配置で全共有範囲に共通する評価を [v0.7.7](lean/GeoThreeFlat.lean) で構成しました。4点で2対2のカットを加えた場合の成立条件と反例は [v0.8.2](lean/GeoFourTarget.lean) にまとめています。

[定理と証明の詳細](lean/README.md#three-site-supply-test-v076) ・ [整数・有理数による独立検算](tests/test_three_supply.py)

## v0.7.5　任意の3点配置における TargetTest

**1〜3点の任意の配置で、モジュラー比較が成立すれば、需要の価格は供給の価格を超えません。** [`three_target`](lean/GeoThreeTarget.lean) は任意の非負カット重みを扱います。共有範囲の重なりや重複、空集合、1点だけのラベル、幅ゼロの辺も許します。さらに `three_quote` では、需要の共有範囲 $T_a$ と供給の共有範囲 $S_i$ を別々に選べます。

全体の幅を $\delta=\Delta(V)>0$、追加セレクタを $k$ ビットとすると、$\operatorname{target}(T,t)\leq\operatorname{supply}(S,x,k)$ から次の不等式が従います。

$$
\sum_a t_a\Delta(T_a)
\leq \delta\log_2\!\left(\sum_i 2^{x_i\Delta(S_i)/\delta}\right)+k\delta .
$$

全体の幅がゼロなら、[価格の定義](lean/PrecisionModel.lean) により両辺ともゼロです。[実内積空間での定理](lean/GeoThreeBound.lean) は、非空の共有範囲について、点が一致する配置も扱います。高精度下界 `three_bound` には、各幅の正値性に加え、従来の `Active`、スペクトル上界、成長率、誤差の仮定が必要です。

### 直線と正三角形だけでは見抜けない例

[3辺の例](lean/GeoThreeExample.lean) では、各辺の需要を5ビット、供給を順に8・8・12ビット、追加セレクタを2ビットとします。

| 配置 | 需要価格 | 供給価格 | 価格条件 |
| --- | ---: | ---: | --- |
| 任意の直線配置 | $10\delta$ | $10\delta$ 以上 | 成立 |
| 単位正三角形 | $15$ | $15$ 以上 | 成立 |
| 辺長が順に $3,3,2$ の二等辺三角形 | $40$ | $8+4\log_2 192<40$ | 不成立 |

二等辺三角形では全体の幅が4で、各分岐の指数はすべて6です。したがって、対数の中の和は $3\cdot 2^6=192$ になります。**この1つの配置で価格条件が破れるため、モジュラー比較を排除できます。** 価格条件が成立する配置だけでは、比較の成立までは結論できません。

証明では供給の分岐列ごとに、カットで孤立する1点を選びます。[その点で読めるビットと残りのビットの関係](lean/GeoSiteBits.lean) を使うと、v0.7.4 の混合誤差付き下界と v0.7.1 の分岐列ごとの価格評価が[有限のテンソル冪で結び付きます](lean/GeoSitePrice.lean)。

**v0.7.5 からの進展**　3点以下で $\delta>0$ の場合、指定スケールの `Flat` の存在は、供給同士の比較 `SupplyTest` と同値です。この `SupplyTest` は [v0.7.6](lean/GeoThreeSupply.lean) で証明しました。

[証明の詳細](lean/README.md#three-site-target-test-v075) ・ [整数・有理数による独立検算](tests/test_three_target.py)

## v0.7.4　混合誤差付き下界と正三角形のモジュラー比較排除

**すべての直線配置で価格不等式を満たしても、モジュラー比較が成立しない具体例を Lean で証明しました。** [3辺の集合](lean/GeoTriangleGap.lean)を $S=(\{0,1\},\{1,2\},\{2,0\})$ とします。需要 $X$ は各辺3ビットの共有ラベルの積、供給 $Y$ は各辺6ビットの共有ラベルの直和で、追加セレクタは0ビットです。[主定理](lean/MixedObstruction.lean) は次の命題を示します。

$$
\neg\bigl(\operatorname{target}(S,3)\leq \operatorname{supply}(S,6,0)\bigr).
$$

ここで $3,6$ は全辺に共通のビット数です。単位正三角形の価格不等式に代入すると、左辺が $9$、右辺が $\tfrac32\log_2 48$ です。上の命題は [モジュラー比較の定義](lean/ModOrder.lean) から直接証明しており、任意の3点での価格定理を仮定しません。

[混合誤差付きの一般下界](lean/MixedLabels.lean) では、単独ラベルを固定した後の需要の各軸の次元を $D_i$、方向 $i$ のスライス数を $r_i$、その1点側の係数の高さを $h_i$ とします。$N=\prod_i D_i<2^q$ の精度で、$2^q$ の整数倍の誤差と絶対値 $2^{-q}$ 以下の誤差を同時に許しても、次の条件が必要です。

$$
1\leq\sum_i \frac{r_i(2h_i+\lceil\log_2 D_i\rceil+1)}{D_i}.
$$

正三角形の例では、需要と供給の冪をともに $n$、精度を $q>18n$、局所写像の高さを $Kn$、コピー数を $|J|$ とすると、[有限段階の評価](lean/MixedTriangle.lean) は

$$
64^n\leq\bigl((2K+22)n+1\bigr)|J|48^n
$$

となります。$|J|^3\leq 2^n$、精度 $q=19n$ を先に指定すると、どの固定した $K$ でも、十分大きな $n$ でこの不等式が破れます。この例は [v0.7.5 の一般定理からも導出](lean/GeoThreeExample.lean) できます。

[証明の流れと定理名](lean/README.md#mixed-errors-and-the-triangle-v074) ・ [誤差と境界条件の独立検算](tests/test_mixed_triangle.py)

## v0.7.3　小さい整数係数による消去と余次元

**各点で成分が $0,\pm1$ のベクトルを1本ずつ選び、混在するスライスをすべて消しながら、需要側に非零の整数を残せる条件を証明しました。** これにより、元のテンソルの整数性を保ったまま、2種類の誤差を評価する準備が整いました。

1点に注目し、長さ $D$ の有理係数ベクトル $r$ 本を列に持つ行列を $F$ とします。各成分 $q$ は $|q|\le 2^h$ かつ $2^h q\in\mathbb Z$ を満たすとします。$F^\top v=0$ を満たす $v\in\{-1,0,1\}^D$ の実線形包の余次元を $s$ とすると、[二値部分和の数え上げ](lean/SmallCount.lean) と [余次元評価](lean/SmallBound.lean) から

$$
2^s\le (s\,2^{2h}+1)^r,\qquad
s\le r\bigl(2h+\lceil\log_2 D\rceil+1\bigr)\quad(D\ge 1)
$$

を得ます。したがって $D-s$ 本の[独立な整数消去ベクトル](lean/SmallBasis.lean)が取れます。たとえば $F$ の唯一の列が $(1,2,4,8,16)^\top/4$ なら、行列のランクは1ですが、すべての二値部分和が異なるので $s=5$ です。係数の制約によるこの差を評価に含めています。

[共有ラベルの一般定理](lean/SmallDemand.lean) は単独ラベルを含む任意のテンソル冪に対応します。[各辺3ビットの正三角形](lean/SmallTriangle.lean) では、$n$ 乗の需要に対し、高さ $h$ の片側係数を持つスライスの総数 $R$ が

$$
(2h+6n+1)R < 64^n
$$

を満たせば、スライス和の収縮は0、需要の収縮は $1\le |k|\le(64^n)^3$ の整数になります。この条件は十分条件です。この収縮を使ったモジュラー比較の排除は [v0.7.4](lean/MixedObstruction.lean) で証明しました。

[証明の流れと定理名](lean/README.md#integer-annihilators-v073) ・ [有理数と整数による独立検算](tests/test_small_annihilators.py)

## v0.7.2　3点配置の誤差なしスライスランク

**3方向のスライスを混ぜても、共有ラベルから作ったテンソルを完全に再現するには、最小の有効次元と同じ本数が必要です。** スライスとは、1点の入力だけに依存する関数と、残りの点の入力に依存する関数の積です。

点 $i$ と他の点が共有するラベルの大きさを掛け合わせた値を $D_i$ とします。点 $i$ だけが読むラベルは固定しても分解の本数が変わらないため、積から除きます。$n$ 乗したテンソルを各方向 $r_i$ 本で分解すると、[3方向の下界](lean/SliceThree.lean) と [最小本数の公式](lean/SliceExact.lean) が得られます。

$$
\frac{r_0}{D_0^n}+\frac{r_1}{D_1^n}+\frac{r_2}{D_2^n}\ge 1,
\qquad
\operatorname{sliceRank}(X^{\otimes n})=\min_i D_i^n .
$$

有理数・実数の両方で証明しました。たとえば3点で3値のラベルを共有し、点0と点1だけでもう1ビット共有すると、有効次元は $(6,6,3)$ です。3方向に $(2,2,1)$ 本を使う分解は $2/6+2/6+1/3=1$ を達成します。総本数を最小にするなら、点2の方向だけで3本あれば足ります。

[正三角形の例](lean/SliceTriangle.lean) では、各辺3ビットの需要のスライスランクは $64^n$ です。各辺6ビットの供給を直和し、セレクタを0とすると、有理数の局所線形写像で完全に再現するためのコピー数 $|J|$ は $64^n\le |J|48^n$ を満たします。したがって $n>0$ で $|J|^3\le 2^n$ なら、完全一致は不可能です。2種類の誤差を許す場合の証明は [v0.7.4](lean/MixedTriangle.lean) を参照してください。

[証明の流れと定理名](lean/README.md#exact-slice-rank-v072) ・ [有理数による独立検算](tests/test_exact_slices.py)

## v0.7.1　直線上の平坦評価と分岐ごとのカット選択

直線上に有限個の点を置き、各共有範囲の幅を最大座標と最小座標の差とします。全体の幅 $\delta$ が正なら、**任意の非空の共有範囲を同時に扱う評価** [`lineValue`](lean/GeoLineFlat.lean) を構成できます。幅の異なる範囲、重複する範囲、同じ座標の点を含んでいても構いません。

- [`line_target`](lean/GeoTarget.lean) と [`line_supply`](lean/GeoSumTest.lean) の両方を証明し、指定スケール $\delta$ の `Precision.Flat` を構成しました。供給のテンソル冪を分岐列に分け、列ごとにカットを選びます。各列の分解を同じ行列にまとめてから、二種類の誤差を含むランク下界を一度だけ適用します。
- [直線上の3点](lean/GeoAdjacent.lean) $0,1,2$ で隣接する2辺をそれぞれ2ビットとした直和の価格は $4$ です。従来のカット評価の和は $2\log_2 5$ でした。
- 一般の非負カット重みでも、[入れ子の共有範囲](lean/GeoChain.lean) では `Flat` が得られます。[星形の辺](lean/GeoStar.lean) と [任意の2つの共有範囲](lean/GeoTwo.lean) では `TargetTest` を証明しました。[直線と星形の高精度下界](lean/GeoTargetBound.lean) では既存のスペクトル・成長・誤差条件を引き継ぎます。

**v0.7.1 時点の課題**　任意のヒルベルト空間配置での `TargetTest` のうち、3点以下の場合は [v0.7.5](lean/GeoThreeTarget.lean) で証明しました。[正三角形の数値例](lean/GeoTriangleGap.lean) は、直線配置で得られる価格不等式だけでは一般の場合を導けないことを示します。

[定理と証明の詳細](lean/README.md#wordwise-comparisons-v071) ・ [行列と分岐列の独立検算](tests/test_geometry_words.py)

## v0.7.0　共有ビットの平均幅とテンソル配置の幾何

有限個の点を任意の実内積空間に置き、点集合 $S$ の幅 $W(S)$ を、点の張る有限次元部分空間での標準ガウスベクトル $G$ から定義します。

$$
W(S)=\sqrt{2\pi}\,\mathbb E\max_{i\in S}\langle G,p_i\rangle.
$$

- [ガウス分布と射影](lean/GeoNormal.lean) を構成し、[2点では距離、3点では三角形の周長の半分](lean/GeoGeometry.lean) になることを証明しました。[凸包](lean/GeoHull.lean) の内部や境界に点を加えても幅は変わりません。
- 有限の脚集合上のダイアディックテンソル $X$ に対し、モジュラー比較で $X$ から得られる共有ビットの積の価値の上限を [評価値](lean/GeoEnvelope.lean) としました。共有範囲 $S_i$ ごとに $t_i$ ビットを持つ積自体では、値が $\sum_i t_i W(S_i)$ に一致します。[点間距離への依存、同時凸性、非負斉次性](lean/GeoInvariant.lean) と [各点の移動に伴う変化の上界](lean/GeoTransport.lean) を証明しました。
- [高精度下界への接続](lean/GeoMain.lean) では、全体の幅 $\delta>0$ に対し、各共有範囲の幅が $0$ または $\delta$ のときに `Precision.Flat` を構成しました。すべて $\delta$ なら、既存のスペクトル・成長・誤差条件のもとで、偶数基数の混合誤差に対する下界が従います。

**v0.7.0 時点の課題**　一般の配置では、スケールを $\delta$ とした `Flat` の存在を [2種類の比較不等式](lean/GeoExtension.lean) と同値にしました。[高精度下界](lean/GeoTransfer.lean) に必要なのはそのうち1種類です。単純なカット評価の和では [直線上の3点で直和の式が破れる](lean/GeoMismatch.lean) ため、別の議論が必要です。論文の任意次元のモジュラー・スペクトル平坦空間の存在定理と、一般の有理テンソルに対するスペクトル汎関数の全公理は未証明です。

[証明の構成と仮定](lean/README.md#geometric-evaluations-v070) ・ [独立した行列ランク検算](tests/test_geometry_cuts.py)

## v0.6.11　再帰深度に依存しない精度と混合誤差の移行

[一様精度定理](lean/LiftTailMain.lean) は、偶数基数 D ≥ 2 について、必要な入力精度を決める倍率 Q をブロック長 n、格子の分母指数 h、再帰深度 g、近似テンソルやその実現写像より先に選べることを示します。所定の格子・コピー比較・分岐条件の下で、入力誤差が D の −Qn 乗以下なら、十分大きい反復数 b で、全出力の剰余の絶対誤差は D の −Cnb 乗以下です。

- [再帰の評価](lean/LiftTailRec.lean) では新しく処理した位置だけを数えます。[十分な履歴枠がある場合](lean/LiftTailWide.lean) は整数値を法 2^M で直接表し、打ち切り誤差をゼロにします。[深度全体の証明](lean/LiftTailDepth.lean) により、固定ブロックの反復数の下限も全深度に共通です。
- [局所写像を既存の分岐に割り当て](lean/LiftTailExpansion.lean)、[DigitConstruction](lean/LiftTailDigits.lean) を証明しました。[混合誤差の移行と高精度下界](lean/LiftTailBound.lean) から桁展開の仮定を除きました。[全スペクトルでの移行](lean/LiftTailSpectrum.lean) は各スペクトル点で非自明なラベルがある場合に適用できます。
- 必要な入力精度と内部の丸め桁数は別の量です。内部の桁数と履歴枠数は深度に依存します。一般の幾何学的下界には引き続き平坦空間の評価条件などが必要です。[証明の仮定と数式](lean/README.md#depth-uniform-precision-v0611) と [分数による独立検算](tests/test_tail_precision.py) を参照してください。

## v0.6.10　再帰世代を横断するコピー数・高さの一様評価

v0.6.9 と同じ整数供給・定数コピー比較を前提に、[一様評価](lean/LiftBudgetMain.lean) と [コピー数の不等式](lean/LiftBudgetGate.lean) を証明しました。固定したブロックと高さ予算に対して、再帰深度 g と誤差目標 C を決める前に定数 L を選べます。

- [各履歴](lean/LiftBudgetHistory.lean) で新しく処理した位置を数え、非ゼロの桁の指数を評価します。[履歴をまとめる操作](lean/LiftBudgetPack.lean) は重複を保存します。
- 十分大きい反復数 b で、各枠の局所写像の係数の絶対値は 2^(Lb) 以下です。ブロック長 n ≥ 24r で精度が十分なら、各枠のコピー数 a は a^(4r) ≤ 2^(nb) を満たします。
- v0.6.10 の評価では必要精度と反復数の下限は g に依存します。枠の総数も g に依存します。[定理の仮定と残る課題](lean/README.md#uniform-resources-v0610) と [整数検算](tests/test_budget.py) を参照してください。

## v0.6.9　全出力座標で共通する再帰履歴と局所線形写像

[主定理 `ATG.Shared.common_histories`](lean/LiftSharedMain.lean) は、固定した再帰深度で、すべての出力座標に同じ履歴リストと同じ局所線形写像を使えることを示します。整数値の供給テンソルに成分 1 があり、実数テンソル X の各正整数乗が一定コピー数で厳密に実現できると仮定します。この実現は実数・複素数のどちらでも使えます。

- [履歴の列挙と再生](lean/LiftSharedTrace.lean) では、ある座標で桁がゼロになってもその座標だけ分岐を消すことはありません。[処理位置の検証](lean/LiftSharedFresh.lean) は同じ位置の再処理を排除します。
- [履歴ごとの局所写像](lean/LiftSharedRouteMaps.lean) を構成し、[共通の写像](lean/LiftSharedTheorem.lean) にまとめます。所定の格子・誤差・深度条件の下で、絶対誤差は全座標で D の −Cb 乗以下です。
- [分数による独立テスト](tests/test_shared_histories.py) は2サイト、3ブロックの全64出力を確認します。

v0.6.9 時点ではコピー数・高さの定量評価を含みません。[定理の条件と依存関係](lean/README.md#shared-histories-and-local-maps-v069) を参照してください。

## v0.6.8　再帰的桁展開と丸め誤差（座標ごとの定理）

[Lean の主定理 `ATG.Radix.mixed_dyadic`](lean/LiftRadixDyadic.lean) は、偶数基数 D、固定深さ g で、整数の高位誤差を含む積を、格子項と未処理の位置が少ない項の和で近似します。各群の厳密な縮約表示と、増幅率・打ち切り誤差の上限を仮定します。十分大きな b に対して、桁数を b に比例させると最終絶対誤差は D の −Cb 乗以下です。

- [符号付き桁と局所写像](lean/LiftPlanes.lean) では同じ入力成分に同じ丸めを使います。
- [再帰](lean/LiftRadixRec.lean) は格子への吸収、微小項の破棄、保持を区別します。[誤差評価](lean/LiftRadixRate.lean) は丸めを導入した節で一度だけ計上します。
- [高位の桁列](lean/LiftRadixCount.lean) は既存の ExponentPlan に単射で対応づけます。[有理数テスト](tests/test_radix.py) は負の商と再帰分岐を独立に検査します。

**v0.6.9 での更新**　座標ごとの保持項リストから、固定深度で全出力に共通する履歴と局所写像まで進みました。全条件を同時に満たす [DigitConstruction](lean/LiftDigits.lean) の証明は v0.6.11 で完了しました。[証明の範囲と数式](lean/README.md#recursive-radix-expansion-v068) を参照してください。

## v0.6.7　スペクトル比較定理と体の拡大

[原論文の命題「Spectral comparison and scalar extension」](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L593-L635) の3項目を、[Lean の一つの定理](lean/CompareTheorem.lean) にまとめました。対象は任意の体上の有限次元テンソルで、端点は有限個かつ2点以上です。

| 主張 | 対応する形式証明 |
| --- | --- |
| 全スペクトル点の空間は点ごとの収束についてコンパクト | [`compact_on_tensors`](lean/CompareTensor.lean) |
| 全点で厳密不等式が成り立てば、全ての冪で共通のコピー数が存在 | [`spectral_comparison`](lean/CompareTensor.lean) |
| 任意の体拡大に対して、基礎体上のテンソル族の同時評価集合が不変 | [`joint_evaluations`](lean/CompareField.lean) |

ここで $X\le Y$ は、各端点の線形写像によって $Y$ から $X$ を厳密に作れることを意味します。相互に制限できるテンソルを同一視し、直和とテンソル積で [可換半環](lean/CompareRing.lean) を構成しました。スペクトル点はこの半環上で制限順序を保ち、0 と 1 を保存する実数値半環準同型です。非負性も証明しています。

$$
\left(\forall\varphi,\ \varphi(X)<\varphi(Y)\right)
\Longrightarrow
\exists C\ge 1,\quad \forall n\ge 1,\quad
X^{\otimes n}\le \bigoplus_{j=1}^C Y^{\otimes n}.
$$

鍵は、$X\otimes Z\le Y\otimes Z$ を満たす一つの非零テンソル $Z$ の存在です。各段階で同じ $Z$ を使えるため、$Z$ を供給するためのコピー数は $n$ に依存しません。この存在証明から最小の $C$ や局所写像を計算する一般アルゴリズムは得ていません。

**v0.6.6 との接続**　[全スペクトル点から `FixedComparison` と `SpectralComparison` を導出](lean/CompareLift.lean) しました。[一般の整数テンソルの通常誤差版と線形分母指数版](lean/CompareTheorem.lean) では、この比較命題を外部から与える必要がなくなりました。従来の `Spectrum` に接続する場合は、各スペクトル点で値が 1 を超えるラベルが少なくとも一つ必要です。全端点で共有するラベルが一つあれば、この条件も自動的に成立します。

**v0.6.7 時点の課題**　一般の混合誤差での [`DigitConstruction`](lean/LiftDigits.lean) と、幾何学的な下界に使う平坦空間の評価条件は別の課題です。今回の命題だけから、有限個の評価テストで全スペクトル点を判定できるとはいえません。

[3端点での証明例](lean/CompareExamples.lean) と [整数演算による独立テスト](tests/test_spectral_comparison.py) を収録しています。[証明の手順と依存関係](lean/README.md#spectral-comparison-and-scalar-extension-v067) も参照してください。

```bash
bash lean/check.sh
python -m unittest discover -s tests -p 'test_spectral_comparison.py' -v
```

## v0.6.6　部分列からモジュラー比較へ

[原論文の移行補題](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1454-L1567) は、近似できる冪がどれほど疎にしか現れなくても、十分大きい**すべての冪**でモジュラー比較ができることを主張します。Lean の `DiagonalLift` は、目標が共有ラベルの積、供給が二進対角テンソルの直和である場合にこの主張を述べたものです。

| 対象 | Lean で証明した内容 |
| --- | --- |
| [全端点が全ラベルを共有](lean/LiftFullProof.lean) | 2 点以上の任意の有限集合で、1 点と残りを分ける行列ランクを使って `DiagonalLift` を証明。実数と複素数、通常誤差と算術誤差の両方に対応。選択ビット数が上極限に等しい場合も含む |
| [一般の整数テンソル](lean/LiftIntegral.lean) | 通常誤差と分母指数が線形以下の算術誤差で、原論文の先行命題から必要な性質 `FixedComparison` を仮定して移行を証明。供給に値 1 の成分があればよく、[目標には不要](lean/LiftRemainder.lean) |
| [ラベルごとに共有範囲が異なる場合](lean/LiftBounds.lean) | 通常誤差の [`ordinary_lift`](lean/LiftOrdinary.lean) と、$h_m=O(n_m)$ の算術誤差の移行を証明。スペクトル比較 `SpectralComparison` と平坦空間の評価 `Flat` のもとで $c_m\ge w_m-o(n_m)$ を導出。可除誤差の大きさに上限は不要 |
| [両方の誤差が残る場合](lean/LiftSeparated.lean) | 近似項と可除誤差の絶対値が $2^{G_m}$ 以下で、微小誤差が $2^{-\omega(n_m+G_m+2)}$ の場合に、スペクトル比較と任意の固定率での可除性から移行を証明。分母上限は不要 |
| [一般の算術誤差](lean/LiftDigits.lean) | **v0.6.11 で証明済み（偶数基数）**。分岐ごとの写像と誤差分解を構成する命題 `DigitConstruction` を切り出した。これとスペクトル比較から、上極限が選択ビット数に等しい場合や選択ビット数が 0 の場合も含めて移行を導出 |

**全端点で全ラベルを共有する場合の必要十分条件**　目標のラベル数を各 $2^{t_i}$、供給の各直和成分のラベル数を $2^{x_i}$ とします。[モジュラー比較が成立する条件](lean/LiftFullOrder.lean) と、空でないラベル集合での [選択ビット数の最小値](lean/LiftFullCost.lean) を Lean で証明しました。

$$
T\preceq_{\rm M} X\otimes D_S(2^k)
\quad\Longleftrightarrow\quad
\prod_i 2^{t_i}\le 2^k\sum_i 2^{x_i},
\qquad
k_{\min}=\max\left(0,\sum_i t_i-\left\lfloor\log_2\sum_i 2^{x_i}\right\rfloor\right).
$$

たとえば目標が $2\times4=8$ 通り、供給が $2+4=6$ 通りなら、最小値は 1 ビットです。追加のコピーと 2 種類の誤差を許しても、0 ビットでは比較できません。供給が $4+4=8$ 通りなら 0 ビットで足ります。ラベルごとに共有する端点が違う場合には、この式を適用できません。

**具体的な下界**　1 種類のラベルを全点が共有するとき、ラベル数 $d$ は任意の正整数で構いません。精度 $q$ が $4d\le 2^q$ を満たせば、分母指数 $h$ の算術誤差に対して、どの 1 点で切って得た行列 $A$ も $d\le 4(2+h)\operatorname{rank}(A)$ を満たします。[有限版と漸近版](lean/LiftSharedBound.lean) とも、`Flat` やスペクトル比較命題を仮定していません。

**なぜ比較の前提が必要か**　前版の `Spectrum` には、[原論文のスペクトル比較命題](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L619-L635) の全条件が入っていません。たとえば、値がちょうど 1 の成分だけに印を付け、その 0–1 行列のランクを返す評価も許します。単位行列の全成分から $2^{-n^2}$ を引くと、この評価は 0 になります。評価点が 1 個あっても前版の条件だけから移行補題が導けないことを [Lean で証明](lean/LiftNonempty.lean) しました。算術誤差版でも、底 $D\ge2$、分母指数 $h_n=n^2$、摂動 $-D^{-n^2}$ を使って同様の反例を証明しました。この反例は抽象的な定義に対するものです。原論文のスペクトル点にはより強い条件があります。

**v0.6.7 での更新**　スペクトル比較命題は証明済みです。可除誤差が微小誤差を大幅に増幅し得る場合の再帰的な桁展開が残ります。[処理履歴の符号化](lean/LiftHistory.lean)、[指数列の個数評価](lean/LiftExponent.lean)、[分岐の合算とモジュラー比較への変換](lean/LiftAssembly.lean) は証明済みです。任意の近似テンソルから各分岐の写像を作り、各段階で生じる丸め誤差を抑える証明は v0.6.11 で完了しました。

```bash
bash lean/check.sh
python -m unittest discover -s tests -p 'test_diagonal_lift.py' -v
```

[厳密計算のテスト](tests/test_diagonal_lift.py) では全項列挙と二段階の打ち切りを照合し、単純な打ち切りが精度を満たさない例も検査します。証明の前提とファイルの対応は [Lean の解説](lean/README.md#diagonal-lifting-v066) にまとめました。

## v0.6.5　モジュラー比較と高精度対角下界

[原論文の定義](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L855-L913) に沿って、各点の基底と二進有理数の成分を持つテンソルを Lean で比較します。任意の $\epsilon>0$ と正整数 $c$ に対し、十分大きいすべての $n$ で、$Y^{\otimes n}$ の直和コピーを高々 $2^{\epsilon n}$ 個使い、局所線形写像で $P_n$ を作ります。次の条件を満たせば $X\preceq_{\rm M}Y$ です。

$$
X^{\otimes n}=P_n+G_n+L_n,\qquad
G_n\in 2^{cn}\mathbb Z,\quad |L_n|\le 2^{-cn}\quad\text{（各成分）}.
$$

写像の係数には共通の高さ上限 $Kn$ が必要です。絶対値は $2^{Kn}$ 以下、分母は $2^{Kn}$ の約数です。$K$ は精度とコピー数の指定に応じて選べます。同じ成分に二種類の誤差が同時に現れても構いません。

| 対象 | Lean での到達点 |
| --- | --- |
| [比較の定義](lean/ModOrder.lean) と [コピー数](lean/ModCopies.lean) | 整数条件 $|J|^r\le 2^n$ をすべての正整数 $r$ で課すことと、論文の実数指数での条件の同値性を証明 |
| [前順序](lean/ModTrans.lean) | 反射律・推移律を証明。二進有理テンソル間の [有理係数による厳密な制限](lean/ModRounding.lean)、[テンソル積の単調性](lean/ModProduct.lean)、[ゼロとの比較](lean/ModZero.lean) も証明 |
| [固定長の倍数から全冪への移行](lean/ModTail.lean) | 目標に値 1 の成分があるとき、各精度で選んだブロック長の十分大きい倍数だけ検査すればよい。[実係数の写像の丸め](lean/ModSynthesis.lean) まで証明 |
| [一般高精度対角下界](lean/PrecisionBound.lean) | **条件付き**。通常誤差版 `ordinary` と算術誤差版 `divisible` を、[評価の条件](lean/PrecisionModel.lean) と部分列からの移行補題 `DiagonalLift` のもとで証明 |
| [二つの端点と任意個の補助脚](lean/PrecisionSlice.lean) | 残りの添字が片方の端点から決まる実数の対角テンソルについて、移行補題を使わずに局所縮約後のランクから有限精度の下界を証明。[漸近版](lean/PrecisionAsymptotic.lean) も収録 |

[一般定理](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1372-L1452) では、共有ラベルの総ビット数が $O(m)$、幾何学的費用が $w_m$、近似のスペクトル費用の上界が $c_m$ とします。各成分の通常誤差が $2^{-\omega(m)}$ なら $c_m\ge w_m-o(m)$。偶数基数 $D$ で、可除誤差が $D^{\lceil\lambda_m m\rceil}$ の整数倍、微小誤差の絶対値が $D^{-\lambda_m m}$ 以下、$\lambda_m\to\infty$ で、微小誤差に $D^{h_m}$ を掛けると整数になる場合の結論は次の通りです。

$$
\max\{0,\,w_m-c_m-\Delta(S)\log_2(2+h_m)\}=o(m).
$$

**v0.6.5 時点で残っていた証明**　[部分列からの移行補題](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1454-L1555) では、任意に疎な部分列上の近似とスペクトルの厳密不等式から、固定長の倍数で使える実係数の局所写像を構成する必要があります。[この工程と移行補題の同値性](lean/PrecisionLift.lean) を示し、[通常誤差の展開](lean/PrecisionTruncate.lean)、[整数桁の誤差評価](lean/PrecisionDigit.lean)、[再帰の深さ](lean/PrecisionBranch.lean) を個別に証明しました。全分岐の写像をコピー数の予算内で組み立てる工程と、論文のスペクトル・平坦空間から評価条件を導く工程が残ります。一般の直和との両立、点のグループ化、任意の切断のランク単調性など、論文の半環前順序に関する補題全体も未完です。

```bash
bash lean/check.sh
python -m unittest discover -s tests -p 'test_mod_order.py' -v
```

[有理数による独立テスト](tests/test_mod_order.py) は、誤差の合成、冪を取った後の丸め、コピー数、ゼロとの比較を検査します。さらに、$J=2^m$、$L=D^{m^2}$、$A_{ij}=L^{i-j}$ のランク 1 の例で、単位行列との差を上下の誤差に分けると $h_m=m^2(J-1)$ に達することを確認します。分母の項だけで対角の主項を賄える例です。

## v0.6.4.post1　前提の検証と、格子の構成を使わない証明

[原論文の境界フラックス補題](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1606-L1623) と [モジュラー不等式](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1877-L1909) は、モジュラーな $k$ 次元平坦空間の存在を前提とします。前の版ではさらに、一般の配置を格子上に組み立てる工程と費用比較を仮定しました。この版では、どの仮定が外せるかを個別に検証しました。

| 対象 | Lean で証明した範囲 |
| --- | --- |
| [補助ワイヤ検査](lean/FlatLocal.lean) | 像にも要求する非負性と集約上界を満たす評価の集合はコンパクト。空集合の上限を $-\infty$ とすると、存在仮定なしで検査と上限の同値性が成立 |
| [最大値の存在](lean/FlatClosure.lean) | 任意の有限配置で距離をいくらでも正確に実現できることと、大域的な許容評価の存在が同値。存在する場合は最大値を達成。存在しない場合は有限配置で正のずれを証明できる |
| [集約上界](lean/FlatGather.lean) | [任意の体上での局所線形写像](lean/StarRestriction.lean) を構成。対応する半環表示があれば、各脚の次元の対数を丸めずに費用を導出 |
| [二端点のスペクトル](lean/MatrixSpectrum.lean) | 任意の体上の有限行列で、正規化されたスペクトル点はランクに一致。非零行列の二端点での値は端点間距離と $\log_2\operatorname{rank}$ の積 |
| [二端点のモジュラー不等式](lean/RankBridge.lean) | 実数の共有ラベル積について、格子・集約・境界費用の仮定なしで証明。通常誤差と任意の整数基数 $D\ge2$ の可除誤差に対応 |
| [二端点の境界フラックス](lean/FluxTerminals.lean) | 逆向きの二つの読み取りが全単射になる任意の符号付き境界符号から大きな符号付き単位部分行列を取り出し、[有限精度と漸近の下界](lean/FluxCodes.lean) を証明 |
| [多端点への拡張](lean/SliceBound.lean) | 理想テンソルの残りの添字が一方の端点から決まる場合、整数格子を保ち二乗誤差を増やさない局所縮約を構成。縮約後の行列に対する下界を証明 |

**単純に仮定を取り除けない理由**　[反例の形式証明](lean/FlatObstructions.lean) では、前の抽象モデルで上限が 1 なのに上界 0 の検査が通る例を構成しました。大域的評価だけが集約条件を破れることが原因です。具体的な半環表示から集約条件が従う場合、新旧の上限は一致します。また、距離 1 で $2^N$ 個の記号を共有する境界符号に費用 $M=0$ を自由に代入すると、フラックスとの差は $N$ になります。これは費用と近似テンソルを結ぶ条件が必要であることを示す例です。

**残る範囲**　任意の多端点配置での原論文全体の形式証明は完了していません。[一般のモジュラー不等式](lean/FlatClosure.lean) では、従来の格子構成と費用評価が与えられれば、許容評価の存在自体も結論として導きます。一般の近似テンソルからこの格子構成を作る工程、選択用テンソルの値と幾何学的な幅の同定は引き続き必要です。

```bash
bash lean/check.sh
python -m unittest discover -s tests -p 'test_flux_codes.py' -v
```

[有限例の追試](tests/test_flux_codes.py) では、4,096 通りの符号付き境界符号と 32 通りの可除誤差の例、4 端点での符号の全 16 通りを厳密計算で確認します。

## v0.6.4　スペクトル空間と補助ワイヤによる上界の移行

[原論文の補題「Testing an upper bound by wires」](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1912-L1951) を、配置ごとの半環と配置間の整合条件を指定する抽象モデルで形式化しました。

**全空間で距離を正確に保つスペクトル評価**に対して $H(Z)\le b$ とします。どんな $\varepsilon>0$ に対しても、元の点と指定した原点を含む有限集合 $U$ と、二値ワイヤの積 $W'$ を先に選べます。すると、距離を増やさない任意の写像 $f$ と、モデルの条件を満たす像の評価に対して

$$
H_f(Z)+H_f(W')\le b+\varepsilon+w(W')
$$

が成り立ちます。$H_f(Z)$ が $b+\varepsilon$ を超える量は、ワイヤが縮んだ長さの合計以下です。同じ点対に何本もワイヤを張ると、わずかな距離の縮みでも合計には本数に比例して効きます。

| Lean で確認した内容 | 証明 |
| --- | --- |
| 正の尺度では単調な半環準同型、尺度 0 では非零テンソルの値が 0 になること、固定した有限配置での完備化 | [WireSpace](lean/WireSpace.lean)・[WireTransport](lean/WireTransport.lean) |
| 任意の有限個の上界に共通する補助点とワイヤ積の存在 | [WireTransfer](lean/WireTransfer.lean)・[WireProduct](lean/WireProduct.lean) |
| 平坦な評価が存在し集約上界を満たす場合の最大値の達成と、任意の正の余裕で検査が通ることとの同値性 | [WireOptimum](lean/WireOptimum.lean) |
| 距離 1 の二点でランク 4 の対角テンソルの値は 2。検査が通る必要十分条件は $b\ge 2$ | [WireExample](lean/WireExample.lean) |
| 近似項 $Z$、誤差項 $L,G$、選択用の共有添字 $J$ の上界を各中心に適用し、v0.6.3 の境界フラックスから条件付きでモジュラー不等式を導く | [WireBoxes](lean/WireBoxes.lean) |

**仮定と限界**　原論文の超極限を使う証明とは別に、全配置の評価値の直積のコンパクト性を使います。補助点や必要本数の探索アルゴリズムは与えません。任意の体上の具体的なテンソルについて、半環・制限関係・配置間の整合性・輸送費用を一括して構成する部分は残っています。モジュラー不等式には格子の構成、境界側の費用条件と、残した項の像での費用上界が引き続き必要です。

```bash
bash lean/check.sh
python -m unittest discover -s tests -p 'test_wires.py' -v
```

[独立した有限モデルのテスト](tests/test_wires.py) は、平面上の 5 点と木の 6 頂点をそれぞれ写像先とする 189 通りと 938 通りを厳密計算で調べます。元の 4 点だけでは距離の損失が 0 のまま評価が 828 から 864 へ増えます。5 点目を加えると、12 ビットの例では全順序対にワイヤを 1 本ずつ張っても不十分で、2 本ずつなら両モデルの全写像で上界が成立します。木の評価には有限モデル用のスコアを使っています。

## v0.6.3　境界フラックスの幾何と漸近下界

方向 $g$ ごとに、境界符号の全体を一意に決める入力脚の集合 $I_g$ を選びます。脚 $j$ がある点を $x_j$、次元を $d_j$、方向に関する測度を $\sigma$ とすると、境界フラックスは

$$
F_B=\int \sum_{j\in I_g}(\log_2 d_j)\,x_j\cdot g\,d\sigma(g)
$$

です。[BoundaryFlux.lean](lean/BoundaryFlux.lean) の `boundary_flux_of_projection` は、固定した脚のグループと方向領域、入力への全単射、総ビット数 $O(N)$、下記の費用条件のもとで

$$
\max(0,F_B-M)=o(N)
$$

を証明します。近似側の上界 $M$ がフラックスを下回る場合も、その差を境界規模 $N$ で割ると 0 に収束します。

| 範囲 | Lean で確認した結果 |
| --- | --- |
| 連続分布を含む方向積分 | [格子の境界和](lean/ContinuousFlux.lean) と、[補助点を遠ざけたときのコピー費用の極限](lean/FluxLimit.lean) |
| 有限次元の操作 | [外積と縮約](lean/FluxExterior.lean)、[読み取り値のコピー](lean/FluxCopy.lean)、[符号を消して対角テンソルを復元する整数線形写像](lean/FluxDecode.lean) |
| 一般の配置 | [費用条件からの漸近下界とモジュラー不等式への接続](lean/FluxAssembly.lean) |
| 2 地点の対角行列 | [距離と対数ランクの積に対する直接証明](lean/FluxRank.lean)。通常の誤差が各成分で $1/(2r)$ 以下なら $r$ 次単位行列のランクは保存されます。二進格子誤差を含む場合にも高精度条件のもとで漸近下界を証明します。 |

**一般の場合は条件付き証明です。** 中点への配置費用、各グループをコピーする際の費用、復元した高精度対角テンソルの下界を仮定しています。個々の代数操作から任意のスペクトル空間でこれらの費用条件を満たす構成を得る部分は未証明です。高精度対角定理については v0.6.11 と v0.7.0 を参照してください。測度の正規化も入力に委ねています。

[独立な平面テスト](tests/test_flux.py) では、辺長 3、4、5 の三角形で 6 領域の積分と極点を検査します。同じ偶数パリティ符号でも、射影が大きい 2 点を入力にすると $F_B=6$、小さい 2 点では $F_B=-6$ です。下界を評価する際は、どの入力脚を選ぶかが重要です。

## v0.6.2　符号付き置換と境界符号

**ランダムな符号付き置換**　有限個の入力脚と出力脚で独立に、各記号の符号と置換を一様に選ぶと、実行列 $V$ について次式が成立します。$d_{\rm in}$ は入力の組み合わせ数です。

$$
\mathbb E[\widetilde V^\mathsf{T}\widetilde V]
=\frac{\|V\|_F^2}{d_{\rm in}}I .
$$

[SignedPermutation.lean](lean/SignedPermutation.lean) が上式を、[Network.lean](lean/Network.lean) が有限段の縮約への拡張を証明します。小さな誤差 $L$ の出現数が多い項をまとめて捨てる際、残差の全成分を同時に抑える符号付き置換が存在します。各項には所定の局所ノルム条件と配線が必要です。展開した項どうしで同じ置換を使えます。

**境界符号**　[Chambers.lean](lean/Chambers.lean) は、有限格子領域の各ラベルについて、加法的な検査式とタイルのコピー条件から境界符号を定義します。各ラベルに一意な最大点を与える方向で、入力側の境界記号を指定すると内部の記号と出力が一意に決まります。どの方向でも同じ境界符号を復元し、符号付きの係数は $0,\pm1$ です。複数ラベルでのサポートの大きさも証明します。

**検証範囲**　[Directional.lean](lean/Directional.lean) は有限個の重み付き方向で線形項が消える条件のもと、境界和を計算します。境界フラックス下界と補助ワイヤの存在については v0.6.3 と v0.6.4 の条件付き証明を参照してください。格子全体の縮約と誤差展開の接続は未証明です。

リポジトリのルートで次のコマンドを実行すると、独立な小規模検査と Lean の全証明を追試できます。

```bash
python -m unittest discover -s tests -p test_boundary.py -v
bash lean/check.sh
```

## v0.6.1　モジュラー不等式の形式化

二進格子で $\alpha=\log_2(1+3\epsilon)$、$\beta=b/(b+q)$、$\theta=1-\alpha-\beta>0$ とします。$h$ は底 2 のエントロピーです。

**2 地点での対数ランク**　[TwoSite.lean](lean/TwoSite.lean) は、v0.6 のブロック構造と誤差条件のもとで、$r>0$、地点間距離 $D\ge0$ に対し、次の不等式を証明します。

$$
\theta\big(D\log_2 r-D\log_2\operatorname{rank}_{\mathbb R}(Z)\big)
\le D\,h(\theta,\alpha,\beta).
$$

まず $\operatorname{rank}_{\mathbb R}(Z)\ge\theta r$ を導きます。整数格子で $\epsilon=b=0$ なら、$G$ が残っても対数ランクは低下しません。2 地点の関数を距離と対数ランクの積として直接定義しており、抽象的なスペクトル量との同一性は証明に含めていません。

**一般の配置**　[Probes.lean](lean/Probes.lean) では、補助ワイヤを付けた有限配置の比較条件を仮定して次式を導きます。$K_L,K_G$ は各誤差の非負の超過コストです。

$$
\theta(w-P)\le\alpha K_L+\beta K_G+\Delta h(\theta,\alpha,\beta).
$$

[Modular.lean](lean/Modular.lean) は、各地点の並べ方を二項定理で数えて上から評価し、許容割合を極限まで下げます。片方または両方の誤差割合がゼロの場合も含みます。[Truncation.lean](lean/Truncation.lean) は小さな誤差の二項和の減衰と、格子上の項をまとめたときの整除性を証明します。

**残る課題**　任意のテンソルから比較条件を満たす配置を構成する部分が未証明です。このうち、符号付き置換の期待値と有限格子の境界符号は v0.6.2 で証明しました。一般のスペクトル下界を無条件で認証する機能はありません。

下記 v0.6.0 の追試コマンドで、$Y=I_2$ の例について適用条件と対数ランクの不等式も確認できます。証明の依存関係は [Lean の解説](lean/README.md) にまとめています。

## v0.6.0　算術的誤差を含むカットランクの下界

[RobustRank.lean](lean/RobustRank.lean) は、分割後の実行列について、$Y=Z+G+L$、$2^b Z$ が整数行列、$G$ の全成分が $2^q$ の整数倍、$\|L\|_F\le\epsilon\|Y\|_F$ のとき、次の下界を証明します。ここで $b,q$ は整数、$b\ge0$、$q\ge1$、$0\le\epsilon<1$ です。

$$
\operatorname{rank}_{\mathbb R}(Z)\ge
\max\left\{0,\frac{(1-\epsilon^2)r}{q+b}
\left(q-\log_2\left(1+\frac{\epsilon}{\sqrt{1-\epsilon^2}}\right)\right)\right\}.
$$

対象の $Y$ には、成分位置が重ならない $r\times r$ の単位行列が $t\ge1$ 個あり、二乗ノルムが $tr$ であると仮定します。共有添字積では $r$ は分割をまたぐ添字の次元の積です。Lean は全体の誤差から条件を満たすブロックの存在を導き、行列式の整除性とグラム行列の固有値から下界を証明します。スペクトル汎関数の仮定は使いません。

### 計算結果の追試

```bash
python examples/export_error.py > DyadicCase.lean
bash lean/check.sh DyadicCase.lean
```

[例](examples/export_error.py) の $Y=I_2$ では $\epsilon^2=1/512$ です。Lean は式の下界と、整数ランクが 1 以上であることを検証します。任意の小規模な入力では `lean_error_certificate(target, z_scaled, g, left, b=b, q=q)` が Lean ソースを返します。第 2 引数は $2^b Z$、第 3 引数は $G$ です。既定の要素数上限は 256 で、検証時間は整数の桁数にも依存します。

Python が軸のグループ化とブロック選択を行います。Lean は出力された行列について、整除性、全体の相対誤差の二乗、選択部分の単位行列と誤差条件を再計算します。整数の下界は対数を安全側に評価できた場合に追加します。式を直接切り上げた値より弱くなる場合があります。

[ErrorSpectrum.lean](lean/ErrorSpectrum.lean) は、原論文のモジュラー不等式とコスト上界を仮定して、エントロピー補正つきのスペクトル下界を導きます。ワイヤの下界も合計コストに関する不等式が前提です。これらの前提や一般の配置でのスペクトル汎関数の構成は未証明です。

## v0.5.0　Lean で基本定理と計算結果を検証する

[Lean 4.19.0 の証明と再現手順](lean/README.md)を追加しました。正三角形の頂点に置いた非零の二値 $2\times2\times2$ テンソルについて、v0.3 と v0.4 の計算結果を全 255 件検証します。Lean のカーネルが上界・下界の局所写像を再計算し、入力番号 1〜255 の網羅性と件数もチェックします。

| $\mathcal P_2(T)$ の検証結果 | 件数 |
| --- | ---: |
| $0$ | 27 |
| $1$ | 54 |
| $3/2$ | 122 |
| $1 \leq \mathcal P_2(T) \leq (3/2)\log_2 3$ | 40 |
| $1 \leq \mathcal P_2(T) \leq 3$ | 12 |

**203 件に厳密値、52 件に上下界を与えています。** 区間の残る入力で、より狭い区間が存在するかどうかは未判定です。[全件の定理](lean/Census.lean)には、各入力の下界または上界の行列を誤って半分にした 510 通りをすべて棄却する検査もあります。

### 基本定理と前提

- [局所写像の合成](lean/Restriction.lean)では、疎表現と全成分の計算の一致、制限関係の反射律・推移律、相互変換可能なテンソルのスペクトル量の一致を証明します。
- [対角テンソルの値](lean/Normalization.lean)では、同じ共有点集合で次元を切り詰める写像を構成し、任意の正整数 $q$ について $H(D_I(q))=\Delta(I)\log_2 q$ を導きます。
- [正三角形の幾何](lean/Geometry.lean)では、座標から各辺の長さ 1、半周長 $3/2$ を導きます。

スペクトル量の結論は、局所写像に対する単調性、共有する 1 ビットの値が $\Delta(I)$ であること、対角テンソルの冪に対する加法性を満たす汎関数の族が空でないことを前提とします。一般の平面配置でこの族を構成する原論文の証明、探索の完全性、Python 自体の形式検証は範囲外です。

### 自分のテンソルを検証する

リポジトリのルートで実行します。Lean と Lake 4.19.0 が必要です。初回は固定したバージョンの mathlib とコンパイル済み依存ファイルを取得します。

```bash
python examples/verify_binary.py
python examples/export_lean.py > W.lean
python examples/export_lean.py --complex > ComplexMatrix.lean
bash lean/check.sh W.lean ComplexMatrix.lean
```

`lean_certificate` は Lean のソースを文字列で返します。`search_bounds` の結果や `optimize_bounds` の `.bounds` を指定できます。結果を省略すると既定の探索を実行します。

```python
from pathlib import Path
from arithmetic_tensor_geometry import lean_certificate, search_bounds

matrix = [[1, 2], [3, 4]]
sites = [(0, 0), (3, 4)]
bounds = search_bounds(matrix, sites)
print(bounds.lower, bounds.upper)  # 5 5
source = lean_certificate(matrix, sites, bounds)
Path("MatrixResult.lean").write_text(source, encoding="utf-8")
```

`bash lean/check.sh MatrixResult.lean` で検証します。Python は出力前に点の配置と区間を再検査します。一般入力の Lean ファイルには係数・共有軸・次元・行列が入り、**配置に依存する $\Delta$ を変数として**上下界が証明されます。上の例で距離を 5 と評価するのは Python 側です。両端の対角添字が同じ場合と、両方の次元が 1 の場合には、等式の証明も出力します。

対象は有理数・複素有理数成分の非零テンソルです。有限の浮動小数点数は格納値を使います。既定の出力上限は `max_entries=256` です。全出力座標を調べるため、サイズ、非零成分数、分数の桁数によっては Lean の計算上限に達する場合があります。

## v0.4.0　PyTorch で分解と局所線形写像を最適化する

[実行例](examples/optimize_bounds.py)では、正三角形に置いた $2\times2\times2$ テンソルのうち、成分 $T_{000}$ だけが 0 で残りが 1 の場合を調べます。

```bash
python -m pip install ".[torch]"
python examples/optimize_bounds.py
```

```python
import sympy as sp
import torch
from arithmetic_tensor_geometry import torch_backend as tb

points = [(0, 0), (1, 0), (sp.Rational(1, 2), sp.sqrt(3) / 2)]
T = torch.ones((2, 2, 2), dtype=torch.float64)
T[0, 0, 0] = 0
run = tb.optimize_bounds(T, points, rank=2, size=2, seed=0)

print(run.baseline.lower, run.baseline.upper)  # 1, (3/2) log₂ 3
print(run.bounds.lower, run.bounds.upper)      # 3/2, 3/2
assert run.bounds.is_exact and run.bounds.verify(T, points)
print(run.cp.relative_error, run.local.relative_error)
print(run.cp.witness.maps)                     # 厳密な再構成行列
print(run.local.witness.maps)                  # 厳密な抽出行列
```

この例では $u=(1,1)^\mathsf{T}$、$e_0=(1,0)^\mathsf{T}$ とすると
$T=u^{\otimes 3}-e_0^{\otimes 3}$ と分解できます。逆方向の写像でも共有対角テンソルを取り出せるので、上下界が一致します。[Lean の具体的な証明](lean/Optimized.lean)で両方向を確認できます。

### 何を最適化するか

| API | 目的 | 検証に成功した場合 |
| --- | --- | --- |
| `tb.optimize_cp(T, rank=r)` | $r$ 個のランク 1 テンソルの和で $T$ を再構成する | 上界の根拠を返す |
| `tb.optimize_local_maps(T, size=q, support=I)` | 各軸の行列を学習し、$T$ を $D_I(q)$ に写す | 下界の根拠を返す |
| `tb.optimize_bounds(T, points, rank=r, size=q)` | 両方を実行し、v0.3 の探索区間を更新する | 改善した端点だけを採用する |

`support` は下界で対角添字を共有する軸の番号です。省略時は全軸を使い、指定外の軸は 1 次元に写します。`rank` は試す CP 項数です。最小ランクを主張するものではありません。

- **数値探索**　複数の初期値から Adam で相対フロベニウス誤差の二乗を最小化します。既定値は `steps=300, restarts=8, lr=0.05, seed=0` です。各試行をバッチとして処理します。入力の勾配や乱数状態は変更しません。
- **結果の読み方**　`MapFit.maps` は数値行列、`initial_error` と `relative_error` は最良の初期誤差と探索後の誤差です。近似結果を `tb.cp_reconstruct(fit.maps)` や `tb.restrict(T, fit.maps)` で再計算できます。再計算時にはデバイスと型をそろえてください。
- **厳密な再検査**　各項のスケールを整理し、方向を有理数に近似します。小規模な場合は一つの行列を有理数体またはガウス有理数体上で解き直します。`max_denominator=16` は方向の近似に使う分母の上限です。元の入力に対する全成分の厳密一致を確認できた場合だけ `witness` を返します。失敗時は `None` になり、対応する端点を維持します。
- **入力と規模**　v0.3 と同じ係数範囲の非零テンソルを扱います。ゼロ入力は `search_bounds` を使います。PyTorch 入力は対応する型・デバイスを引き継ぎ、`dtype` と `device` で変更できます。数値探索は float32、float64、complex64、complex128 に対応し、厳密検査は CPU 上で行います。`max_entries=100_000` を入力と各行列に適用し、全初期値のパラメータ数と最大中間配列の要素数の合計を 1,600 万までに制限しています。

### 二値テンソル全件での追試

一辺 1 の正三角形上で、非零の二値 $2\times2\times2$ テンソル全 255 件を列挙しました。v0.3 の既定の探索で上下界が離れた 138 件に限り、上記の設定で `rank=2, size=2` を試した結果です。

| 探索 | 上下界が一致 | 区間が残った件数 |
| --- | ---: | ---: |
| v0.3 | 117 件 | 138 件 |
| v0.4 を追加 | **203 件** | 52 件 |

今回の実行では下界が 86 件、上界が 23 件で改善しました。上界が改善した 23 件は下界も改善したため、新たに確定した件数は 86 件です。この全 86 件について、[Lean で行列の全成分を再検査](lean/BinaryData.lean)し、[スペクトル汎関数の仮定](lean/README.md)と正三角形の半周長のもとで値が $3/2$ であることを証明しました。探索の収束や任意の入力での成功率は保証していません。

```bash
python examples/benchmark_binary.py
bash lean/check.sh
```

集計には PyTorch 2.6.0 CPU、float64 を使用しました。環境によって最適化の経路や復元できる行列が変わる場合があります。再計算した行列を Lean で検証する手順は [lean/README.md](lean/README.md) にあります。

## v0.3.0　一般テンソルの上下界を探索する

`search_bounds` はテンソルの成分と点の配置を受け取り、平面上のスペクトル量 $\mathcal P_2(T)$ を挟む区間と、両端を検証できる局所線形写像を返します。入力の分解や符号の構造を事前に指定する必要はありません。

[実行例](examples/search_bounds.py)は `python examples/search_bounds.py` で再現できます。次の例では、正三角形に置いた 3 軸の XOR テンソルを調べます。

```python
import numpy as np
import sympy as sp
from arithmetic_tensor_geometry import search_bounds

xy = [(0, 0), (1, 0), (sp.Rational(1, 2), sp.sqrt(3) / 2)]
parity = np.array([[[1, 0], [0, 1]], [[0, 1], [1, 0]]])

base = search_bounds(parity, xy, basis_changes=False)
print(base.lower, base.upper)               # 1 3

result = search_bounds(parity, xy, budget=128)
print(result.lower, result.upper)           # 3/2 3/2
print(result.gap, result.is_exact)          # 0 True
print(result.verify(parity, xy))            # True
print(result.lower_witness.method)          # hadamard/coordinate
print(result.upper_witness.method)          # hadamard/fibers
```

| 正三角形での入力 | 下界 | 上界 | 結果 |
| --- | ---: | ---: | --- |
| XOR、元の基底のみ | 1 | 3 | 区間 |
| XOR、基底変換あり | 1.5 | 1.5 | 厳密値 |
| W テンソル（001, 010, 100 のみ 1） | 1 | 約 2.37744 | 区間 |

### なぜ区間が得られるのか

$X\le Y$ を「各点で別々に線形写像を作用させて $Y$ から $X$ を作れる」と定義します。探索で次の 2 つの変換が見つかったとします。

$$
D_I(q)\ \le\ T\ \le\ D_J(r).
$$

原論文の単調性と共有添字の値を使うと、どの適合するスペクトル汎関数についても両端の値が共通なので、上限を取っても次の不等式が成り立ちます。

$$
\Delta(I)\log_2 q \le \mathcal P_2(T) \le \Delta(J)\log_2 r.
$$

- **下界**　座標の選択と行のスケーリングで対角テンソルを取り出します。ほかの軸を固定または総和して得た行列から、可逆な小行列を使って取り出す方法も試します。対角以外の成分の消滅まで検査します。
- **上界**　分離可能な軸を切り出し、非ゼロのファイバー（1 軸以外を固定したベクトル）や行列スライスのランク分解から CP 分解を構成します。元の全成分との一致を検査します。
- **基底の探索**　小規模な配列では各軸の列空間への圧縮を試し、全軸の長さが 2 の場合はアダマール変換も試します。得られた写像を元の基底に戻して再検査します。
- **停止判定**　検証済みの下界の最大値と上界の最小値を保持します。`is_exact` は記号式の一致で判定します。幅が小さいだけの区間はそのまま返します。

[Lean 4 の証明と実行手順](lean/README.md)では、原論文の上記の性質と汎関数の族が空でないことを仮定して、局所写像による上下界、有限回の区間の更新、両端一致時の厳密性を証明しています。[XOR の証明](lean/Parity.lean)では、下の具体的な写像を使って両方向の全成分も検査します。Python の探索コード自体や、任意の入力で上下界がいつか一致することは証明対象に含みません。

### 候補を個別に検査する

`DiagonalWitness(support, size, maps)` は、対角添字を使う点番号、添字の次元、各点の行列を保持します。行列の形状はすべて `(出力次元, 入力次元)` です。対角側の次元は `support` 内で `size`、外で 1 です。

```python
from arithmetic_tensor_geometry import DiagonalWitness

# 上の XOR テンソルを使う。H は正規化していないアダマール行列。
H = sp.Matrix([[1, 1], [1, -1]])
lo = DiagonalWitness((0, 1, 2), 2, [H / 4, H, H])
hi = DiagonalWitness((0, 1, 2), 2, [2 * H, H / 2, H / 2])
assert lo.certifies_lower(parity)
assert hi.certifies_upper(parity)
checked = search_bounds(parity, xy, budget=0,
                        lower_witnesses=[lo], upper_witnesses=[hi])
assert checked.is_exact and checked.verify(parity, xy)
```

### 入力範囲と探索量

- 係数には実部・虚部が有理数の値を使います。有限の浮動小数点入力は格納された二進値を厳密な有理数に変換します。丸める前の値や観測誤差に関する保証はありません。固定座標を 1 軸につき 1 点、重複なく与えます。ゼロテンソルの値は $-\infty$ です。
- `budget=128` は各基底で上下それぞれの初期候補に加えて試す回数の上限です。`budget=0` では初期候補と明示的に渡された写像を検査します。`lower_checked` と `upper_checked` は検査した写像組の数です。
- 密配列の要素数は既定で `max_entries=100_000` までです。追加の基底探索は 3 軸以上、4,096 要素以下、各軸 32 以下で行います。`basis_changes=False` で無効にできます。厳密演算の時間とメモリは成分のビット長や行列サイズにも依存します。
- 得られる区間の対象は $\mathcal P_2$ です。最小の CP 項数や GPU の実行時間、通信バイト数を直接与えるものではありません。

## v0.2.0 で追加した厳密計算

[動作例](examples/exact.py)は `python examples/exact.py` で実行できます。SymPy は標準の依存関係に含まれます。従来の `SharedProduct` と `TwoErrorBound` は引き続き浮動小数点で計算します。

### 1. 正三角形の一辺を変数のまま扱う

```python
import sympy as sp
from arithmetic_tensor_geometry import ExactSharedProduct, SharedIndex, evaluate

a = sp.Symbol("a", positive=True)
y = ExactSharedProduct(
    [(0, 0), (a, 0), (a / 2, sp.sqrt(3) * a / 2)],
    [SharedIndex((0, 1, 2), 2)],
)
w = y.cost_exact()
print(w)                               # 3*a/2
print(y.projected_cost_exact())        # 3*a/2
print(sp.diff(w, a))                   # 3/2
print(evaluate(w.subs(a, sp.sqrt(2)), digits=80))
```

`cost_exact()` は凸包の半周長、`projected_cost_exact()` は各カットの行列ランクの対数の積分から同じ値を導きます。`convex_hull_exact`、`half_perimeter_exact`、`diameter_exact` は座標だけでも使えます。

- 整数、`Fraction`、`Decimal`、`sp.Rational`、`sp.sqrt` などを利用できます。小数の 0.1 を厳密に指定するには `Decimal("0.1")` または `sp.Rational(1, 10)` を使ってください。`float` は格納済みの二進数を有理数に変換します。
- 変数を使う場合は、点の順序や向きを判定できる仮定を指定してください。順序が決まらないときは `ValueError` を返します。代入する値も仮定を満たす必要があります。
- `evaluate(expr, digits=80)` は式を指定した有効桁数で数値化します。自由変数には先に値を代入します。数値評価の結果は丸めを含みます。厳密な等式を確認するには、厳密式同士の差を `sp.simplify` などで簡約してください。

### 2. 有限アーベル群の符号テンソル

正方形の 4 頂点で、3 を法として $(x,y,x+y,x-y)$ を共有します。2 つの生成元の線形結合で 9 個の符号語が得られます。どの 2 成分からも $(x,y)$ を復元できます。

```python
from arithmetic_tensor_geometry import AbelianCode

code = AbelianCode(
    [(0, 0), (1, 0), (1, 1), (0, 1)],
    moduli=[3, 3, 3, 3],
    generators=[(1, 0, 1, 1), (0, 1, 1, -1)],
)
print(code.shape, code.nnz)            # (3, 3, 3, 3) 9
print(code.projection_size([0, 1]))   # 9
print(code.cut_rank([0]))             # 3
print(code.cut_rank([0, 1]))          # 9
print(code.cost_exact())              # 2*sqrt(2)*log(3)/log(2)
print(code.cost(digits=80))           # 4.482950928745271...
```

各点の群は巡回群の直積で指定します。たとえば `moduli=[2, (3, 2)]` は、第 1 点に $\mathbb Z/2$、第 2 点に $\mathbb Z/3\times\mathbb Z/2$ を置き、生成元を 3 成分の整数列で与えます。`offset=(0, 1, 0)` を渡すとアフィン剰余類を扱えます。平行移動では各カットの行列ランクもコストも変わりません。`AbelianCode.from_shared_product(y)` で共有添字の積も同じ基底の符号に変換できます。

部分群 $C$ を指定すると、原論文の付録 A に従って次の式でカット $S$ の行列ランクを求めます。

$$
r_C(S)=\frac{|\pi_S C|\,|\pi_{S^c} C|}{|C|}.
$$

各射影の位数は、法を表す対角行列と生成元の列から作った格子のエルミート標準形を使って計算します。`cut_rank()` と `cost_exact()` は符号語を列挙せず、`dense()` だけが配列を作ります。

平面では、ガウス積分を半回転分の方向積分に変換できます。方向 $u=(\cos\theta,\sin\theta)$ への射影を $t_1\le \cdots\le t_n$ とし、先頭 $i$ 点の集合を $S_i$ とおきます。

$$
\mathcal P_2(T_C)=\frac12\int_{-\pi/2}^{\pi/2}
\sum_{i=1}^{n-1}(t_{i+1}-t_i)\log_2 r_C(S_i)\,d\theta .
$$

点の投影順が変わる角度で区間を分け、各区間で $(\sin\theta,-\cos\theta)$ を使って解析的に積分します。[独立検算](tests/test_gaussian.py)では、小さな配列から特異値分解でランクを求め、32,768 方向で数値積分した結果と照合します。この公式の適用範囲は共有添字の積と有限アーベル群の符号・剰余類です。

### 3. 浮動小数点の範囲を超える誤差

```python
from arithmetic_tensor_geometry import ExactSharedProduct, ExactTwoErrorBound, SharedIndex, evaluate

wire = ExactSharedProduct([(0, 0), (1, 0)], [SharedIndex((0, 1), 2)])
d = 1 << 1200
bound = ExactTwoErrorBound.from_scaled(
    wire, [[d, -d*d], [-1, d]], [[0, d], [0, 0]], b=1200, q=1200,
)
print(evaluate(bound.epsilon, 40))       # 4.1066737802...e-362
print(evaluate(bound.alpha, 40))         # 1.7774033691...e-361
print(evaluate(bound.rank_lower_bound([0]), 40))
```

`ExactTwoErrorBound` は `ExactSharedProduct` に対して、後述の `TwoErrorBound` と同じ下界を記号式で返します。この例では $\epsilon=1/(2^{1200}\sqrt{2})$ です。差が小さい場合に備えて、`evaluate` は入力に含まれる整数の大きさに応じて作業精度を上げます。数値化は区間演算による誤差保証や形式証明を伴いません。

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
python -m unittest discover -s tests_torch -v
```

基本テストは `tests/`、PyTorch 専用のテストは `tests_torch/` に分けています。CI では Python 3.12 で両方を実行します。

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

凸包の頂点選択は CPU で行い、辺の長さは入力テンソル上で計算します。凸包の頂点が入れ替わる場所や点の衝突では微分が一意に定まらないことがあります。PyTorch がない環境では PyTorch 関連のテストをスキップします。

## 計算の範囲

- `cost()`、`cut_rank(left)` は添字の記述から計算します。`dense()` は要素数が既定で 100 万を超えると停止します。各軸では後に指定した添字ほど速く変わります。
- `flatten(tensor, left)` は左側の軸を行、残りを列にまとめます。`exact_rank(matrix)` は小規模な整数行列に対して有理数体上のランクを返します。一般の最小 CP ランクを決定する機能はありません。
- `restrict(tensor, maps)` は各軸に 1 枚ずつ、形状 `(出力次元, 入力次元)` の行列を作用させます。NumPy と PyTorch の両方で利用できます。
- 厳密な記号式を返す API と、浮動小数点で値を返す API を区別してください。一般テンソルの上下界が一致した場合は厳密値を返します。Lean で検証した漸近定理の範囲と残る仮定は各バージョンの説明を参照してください。数体上の一般比較定理は対象外です。

## 参照箇所

OpenAI, [*Arithmetic tensor geometry* (December 11, 2026)](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) ・ [LaTeX source](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex)

- `thm:geometric-cost`、`cor:no-saving` — 平面上のコストと 1 コピー当たりの下界
- `thm:robust-cut-rank` — 2 種類の誤差がある場合の行列ランク
- `modular:def:modorder`、`modular:thm:diagonals`、`modular:lem:diagonal-lift` — モジュラー比較と高精度下界
- `modular:thm:modular-hyper` — エントロピーを使った下界の 2 進・平面の場合
- 付録 A `thm:code-cut` — 有限アーベル群の符号とそのアフィン剰余類に対するガウス切断公式

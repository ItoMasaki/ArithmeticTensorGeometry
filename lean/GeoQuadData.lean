import GeoWeighted

/-! Coordinates for a four-site cut measure. Singleton and balanced
masses count both orientations. Pairs and the full set determine all
widths, since a triple has width equal to half its perimeter. -/
namespace ATG.Geo
open Finset

/-- In the order specified by e, a, b and c are the weights of the
partitions 01|23, 02|13 and 03|12 respectively. -/
structure Profile (P : Cuts (Fin 4)) (e : Equiv.Perm (Fin 4))
    (s0 s1 s2 s3 a b c : ℝ) : Prop where
  total : width P.w univ = s0+s1+s2+s3+a+b+c
  d01 : width P.w {e 0,e 1} = s0+s1+b+c
  d23 : width P.w {e 2,e 3} = s2+s3+b+c
  d02 : width P.w {e 0,e 2} = s0+s2+a+c
  d13 : width P.w {e 1,e 3} = s1+s3+a+c
  d03 : width P.w {e 0,e 3} = s0+s3+a+b
  d12 : width P.w {e 1,e 2} = s1+s2+a+b

end ATG.Geo

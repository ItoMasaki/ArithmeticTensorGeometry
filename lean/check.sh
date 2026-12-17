#!/usr/bin/env bash
set -euo pipefail
proofs="$(cd "$(dirname "$0")" && pwd)"
mathlib="${MATHLIB_DIR:-$proofs/.mathlib}"
rev=c44e0c8ee63ca166450922a373c7409c5d26b00b
if [[ ! -d "$mathlib" ]]; then
  git clone --quiet --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git "$mathlib"
fi
inputs=()
for path in "$@"; do
  [[ -f "$path" && "$path" == *.lean ]] || { echo "Expected a Lean input file" >&2; exit 1; }
  inputs+=("$(cd "$(dirname "$path")" && pwd)/$(basename "$path")")
done
cd "$mathlib"
[[ "$(git rev-parse HEAD)" == "$rev" ]] || { echo "Expected mathlib $rev" >&2; exit 1; }
if [[ ! -f .lake/build/lib/lean/Mathlib/Analysis/RCLike/Basic.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/PolarCoord.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Probability/Distributions/Gaussian.olean ||
      ! -f .lake/build/lib/lean/Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Analysis/InnerProductSpace/PiL2.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Analysis/InnerProductSpace/Projection.olean ||
      ! -f .lake/build/lib/lean/Mathlib/MeasureTheory/Integral/Bochner/Set.olean ||
      ! -f .lake/build/lib/lean/Mathlib/LinearAlgebra/Basis/VectorSpace.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Order/Zorn.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Topology/Compactness/Compact.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Topology/Instances/Real/Lemmas.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Topology/Order/Compact.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Analysis/Convex/Topology.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Analysis/Convex/Jensen.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Analysis/Calculus/LocalExtr/Basic.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/ExpDeriv.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Analysis/Convex/SpecificFunctions/Basic.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Data/Fintype/Perm.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Data/Nat/Log.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Analysis/Complex/Basic.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Analysis/SpecificLimits/Normed.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/Pow/Real.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Topology/Sequences.olean ||
      ! -f .lake/build/lib/lean/Mathlib/MeasureTheory/Integral/DominatedConvergence.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Topology/MetricSpace/Completion.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Topology/MetricSpace/Pseudo/Pi.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Data/Matrix/Block.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Data/Matrix/Kronecker.olean ||
      ! -f .lake/build/lib/lean/Mathlib/LinearAlgebra/Vandermonde.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/Log/NegMulLog.olean ||
      ! -f .lake/build/lib/lean/Mathlib/LinearAlgebra/Matrix/PosDef.olean ||
      ! -f .lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/Log/Basic.olean ]]; then
  lake exe cache get Mathlib/Probability/Distributions/Gaussian.lean \
    Mathlib/Analysis/SpecialFunctions/PolarCoord.lean \
    Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean \
    Mathlib/Analysis/InnerProductSpace/PiL2.lean Mathlib/Analysis/InnerProductSpace/Projection.lean \
    Mathlib/MeasureTheory/Integral/Bochner/Set.lean \
    Mathlib/Analysis/RCLike/Basic.lean Mathlib/Analysis/SpecificLimits/Normed.lean \
    Mathlib/LinearAlgebra/Basis/VectorSpace.lean \
    Mathlib/Order/Zorn.lean \
    Mathlib/Topology/Compactness/Compact.lean \
    Mathlib/Topology/Instances/Real/Lemmas.lean \
    Mathlib/Topology/Order/Compact.lean \
    Mathlib/Analysis/Convex/Topology.lean \
    Mathlib/Analysis/Convex/Jensen.lean \
    Mathlib/Analysis/Calculus/LocalExtr/Basic.lean \
    Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean \
    Mathlib/Analysis/Convex/SpecificFunctions/Basic.lean Mathlib/Analysis/Complex/Basic.lean \
    Mathlib/Data/Fintype/Perm.lean Mathlib/Data/Nat/Log.lean \
    Mathlib/Analysis/SpecialFunctions/Pow/Real.lean Mathlib/Topology/Sequences.lean \
    Mathlib/Analysis/SpecialFunctions/Log/Basic.lean \
    Mathlib/Data/Matrix/Block.lean Mathlib/Data/Matrix/Kronecker.lean \
    Mathlib/Topology/MetricSpace/Completion.lean Mathlib/Topology/MetricSpace/Pseudo/Pi.lean \
    Mathlib/MeasureTheory/Integral/DominatedConvergence.lean Mathlib/LinearAlgebra/Vandermonde.lean \
    Mathlib/Analysis/SpecialFunctions/Log/NegMulLog.lean \
    Mathlib/LinearAlgebra/Matrix/PosDef.lean Mathlib/Data/Real/StarOrdered.lean \
    Mathlib/Data/Matrix/Rank.lean Mathlib/LinearAlgebra/Dimension/StrongRankCondition.lean \
    Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean \
    Mathlib/Tactic/FinCases.lean Mathlib/Tactic/NormNum.lean Mathlib/Tactic/Ring.lean
fi
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
lean --version
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
modules=(LocalMaps Bounds Restriction Normalization Geometry Scalars Replay
         Parity Refinement Optimized BinaryCheck BinaryData IntervalCheck IntervalData Census
         Dyadic Frobenius RobustRank ErrorReplay ErrorSpectrum
         Modular TwoSite Truncation Probes
         SignedPermutation Propagation Discard Network
         BoundarySweep Lattice Chambers Directional
         FluxCapacity FluxPoles FluxExterior FluxInterpolation FluxCopy FluxVandermonde
         FluxDecode ContinuousFlux FluxLimit BoundaryFlux FluxAssembly FluxRank
         SpectralRules WireCost WireCompact WireMetric WireScale WireTransfer WireSpace
         WireTransport WireOptimum WireProduct WireExample WireBoxes
         FlatLocal FlatGather StarRestriction FlatClosure FlatObstructions
         Radix SharedBlocks FluxFiber FluxReadings FluxMinor FluxCodes FluxTerminals
         MatrixSpectrum RankBridge SignSlice SliceLocal SliceBound
         ModHeight ModOrder ModCopies ModCompose ModAccuracy ModExact ModTrans
         ModRounding ModZero ModProduct ModPin ModTail
         PrecisionSlice PrecisionAsymptotic PrecisionLimit PrecisionBlock PrecisionGap PrecisionLoss
         PrecisionLabels PrecisionSupply PrecisionNoise PrecisionModel
         PrecisionBudget PrecisionRateGap PrecisionBound
         PrecisionBranch PrecisionDigit PrecisionTruncate ModReal ModSynthesis PrecisionLift
         LiftCore LiftFlatten LiftJoin LiftSum LiftBatch LiftReal LiftCount LiftRetain
         LiftError LiftHigh LiftRepeat LiftGrid LiftSelector GeoSupplyMono LiftOrdinary
         LiftMixed LiftMixedError LiftMixedCount LiftSeparated LiftPack
         LiftMatrixNoise LiftRates LiftShared LiftSharedSpectrum LiftSharedProof LiftSharedBound
         LiftRemainder LiftIntegral
         LiftObstruction LiftBounds LiftHistory LiftExponent LiftAssembly LiftDigits
         LiftFull LiftFullSpectrum LiftFullRates LiftFullProof LiftFullGrowth LiftFullOrder
         LiftFullCost LiftNonempty
         PrecisionBudgetNormalize PrecisionBudgetZero PrecisionBudgetGrid PrecisionBudgetSharp
         PrecisionBudgetFrontier PrecisionBudgetCriterion
         CompareBase CompareCompact CompareCatalyst ComparePolynomial CompareAdjoin
         CompareZorn CompareValue CompareStrict CompareSeparator CompareExtension
         CompareRaw CompareRawMaps CompareRawAdd CompareRawMul CompareDistrib
         CompareRawPower CompareRawBounds CompareRing ComparePower CompareLaws
         CompareNatural CompareTensor CompareMap CompareCode CompareProjection
         CompareDescent ComparePolyRate CompareField CompareFamily CompareFamilyClass
         CompareLabel CompareLabelClass CompareSupply CompareTranslate CompareLift
         CompareMatrixPower CompareMatrix CompareMatrixLift CompareScalar
         CompareTheorem CompareExamples
         LiftRadix LiftPlanes LiftRadixSum LiftRadixStep LiftRadixRec
         LiftRadixBuild LiftRadixRate LiftRadixTheorem LiftRadixHigh
         LiftRadixMixed LiftRadixComplete LiftRadixCount LiftRadixDyadic
         LiftSharedSchedule LiftSharedStep LiftSharedRec LiftSharedMaps
         LiftSharedWalk LiftSharedHigh LiftSharedWhole LiftSharedPlane
         LiftSharedError LiftSharedGroups LiftSharedTheorem LiftSharedPowers
         LiftSharedCopies LiftSharedTrace LiftSharedRouteMaps LiftSharedFresh
         LiftSharedGrowth LiftSharedCut LiftSharedMain
         LiftBudgetCount LiftBudgetBlock LiftBudgetLeading LiftBudgetDigits
         LiftBudgetPlane LiftBudgetSource LiftBudgetRoute LiftBudgetHistory
         LiftBudgetRows LiftBudgetUniform LiftBudgetSlots LiftBudgetPack
         LiftBudgetMain LiftBudgetGate
         LiftTailSums LiftTailMass LiftTailPower LiftTailRate
         LiftTailPay LiftTailStep LiftTailRec LiftTailError
         LiftTailRows LiftTailUniform LiftTailPack LiftTailWide
         LiftTailDepth LiftTailMain LiftTailNoise LiftTailExpansion
         LiftTailDigits LiftTailBound LiftTailSpectrum PrecisionBudgetTransfer
         GeoCut GeoPower GeoDense GeoLabels GeoSupply
         GeoFactor GeoCompare GeoCapacity GeoPrice GeoFlat
         GeoBound GeoDiversity GeoLine GeoWeighted GeoExtreme
         GeoIntegrate GeoMean GeoRadial GeoEuclidean GeoGaussian
         GeoNormal GeoConvex GeoGeometry GeoIsometry GeoHull
         GeoHilbert GeoSpan GeoEnvelope GeoInvariant GeoTransport
         GeoJensen GeoExtension GeoTransfer GeoMismatch GeoMain GeoBudgetCut GeoBudgetCutSharp
         GeoEndpoints GeoGrowth GeoWords GeoWordCost GeoLineEnds GeoStar
         GeoRead GeoPorts GeoRoute GeoWordRank GeoFinite GeoTarget
         GeoExtract GeoTypes GeoMenuSize GeoSelect GeoSumTest GeoLineFlat
         GeoAdjacent GeoRanges GeoTwo GeoChain GeoTriangleGap GeoTargetBound
         SliceBase SlicePin SliceSelect SliceSites SliceGram SlicePower
         SliceProjector SliceTrace SliceAction SliceLoss SliceLower
         SliceUpper SliceCount SliceExact SliceThree SliceWordChoice SliceWords SliceTriangle
         SmallCoordinates SmallImage SmallKernel SmallCount SmallGrowth SmallBound SmallBasis
         SmallSpan SmallCancel SmallProjector SmallRebuild SmallCover SmallIntegral
         SmallSurvival SmallEmbed SmallExtend SmallDemand SmallTriangle
         MixedContract MixedLower MixedLabels MixedWords MixedSize
         MixedTriangle MixedGrowth MixedObstruction
         GeoSiteBits GeoSitePrice GeoThreeTarget GeoThreeBound GeoThreeExample
         GeoSelectorTag GeoDominantMenu GeoSiteSelect GeoThreeSupply GeoSupplyPlacement GeoSupplyExample
         GeoCommon GeoSupplyCover GeoCommonOrder GeoThreeFlat
         GeoCommonBounds GeoCommonHilbert GeoCommonExample
         PartitionBase PartitionCuts PartitionFour PartitionRank PartitionFixed
         PartitionFree PartitionContract PartitionDiagonal
         PartitionPacking PartitionGreedy PartitionWords
         PartitionTarget PartitionLabels PartitionPath
         PartitionBounded PartitionPivot PartitionSupport PartitionSigned
         PartitionResidual PartitionMixed PartitionUnbounded PartitionAttain
         PartitionMixedRank PartitionMixedTarget PartitionSupply PartitionMixedWords
         PartitionRate PartitionMixedPath
         GeoFourProjection GeoFourEnergy GeoFourMinor GeoFourRank
         GeoFourSpan GeoFourFactor GeoFourLoss GeoFourWords GeoFourChoice
         GeoFourPrice GeoFourTarget GeoFourExample GeoFourApprox GeoFourHilbert GeoFourPacking GeoBudgetBridge
         GeoFourNetwork GeoFourSchedule GeoFourEncode GeoFourRun
         GeoFourClifford GeoFourSquare GeoFourGap
         GeoFourCounterexample GeoFourMetric
         GeoQuadDistance GeoQuadData GeoQuadProfile GeoQuadBuild GeoQuadSupport
         GeoQuadFactor GeoQuadTree GeoQuadQuote GeoQuadHilbert GeoQuadSharp
         GeoQuadConvex GeoQuadCycle GeoQuadDiagonal GeoQuadCrossing GeoQuadBoundary GeoQuadClifford
         GeoDualMatch GeoDualTrim GeoDualTree GeoDualPrice GeoDualOptimize
         GeoDualQuote GeoDualGeneral GeoDualCertificate
         GeoDualRectangle GeoDualNetwork GeoDualExample
         GeoJointData GeoJointWeights GeoJointPayoff GeoJointMin GeoJointEntropy
         GeoJointScale GeoJointDuality GeoJointMix GeoJointTarget GeoJointFaces
         GeoJointWeighted GeoJointCombine GeoJointTriangle GeoJointNetwork
         GeoJointGap GeoJointWitness GeoJointExample GeoJointExact GeoJointSharp
         GeoRegionDistance GeoRegionSquare GeoRegionLimit GeoRegionIndex
         GeoRegionChord GeoRegionData GeoRegionGrid GeoRegionRefine
         GeoRegionVertices GeoRegionDuality GeoRegionBound GeoRegionTarget
         GeoRegionBias GeoRegionClifford GeoRegionExample GeoRegionReplay
         GeoGramData GeoGramMinors GeoGramMetric GeoGramNegative
         GeoGramRank GeoGramRealize GeoGramCut GeoGramWidths GeoGramFull
         GeoGramInterval GeoGramScale GeoGramExamples GeoGramAmbiguity
         GeoGaussData GeoGaussTilt GeoGaussSplit GeoGaussSlice GeoGaussCone
         GeoGaussPolar GeoGaussWedge GeoGaussEdges GeoGaussVertex GeoGaussSupport
         GeoGaussFlat GeoGaussExample GeoGaussWidth GeoGaussTarget
         GeoGramCompact GeoGramMinimum GeoGramEqual GeoGramSeparation
         GeoGramFinite GeoGramSurplus GeoGramTarget
         GeoRmsGeometry GeoRmsMass GeoRmsSlope GeoRmsPrice GeoRmsBaseline
         GeoRmsRhombus GeoRmsSharp GeoRmsRegionGap GeoRmsClifford GeoGramComparison
         GeoAsymData GeoAsymTriangular GeoAsymFrame GeoAsymGrid GeoAsymPrice
         GeoAsymNormalize GeoAsymOptimal GeoAsymSplit GeoAsymLine GeoAsymSharp
         GeoAsymRms GeoAsymEstimate GeoAsymTarget GeoAsymCompare
         GeoAsymExample GeoAsymWitness GeoAsymClifford
         PrecisionBatchView PrecisionBatchSlots PrecisionBatch PrecisionBatchShared
         PrecisionRebatch PrecisionRebatchRel PrecisionRebatchCard
         PrecisionRateLog PrecisionRebatchMenu PrecisionRebatchLog
         PrecisionRateAmplify PrecisionRateKraft PrecisionRateSlots PrecisionRateCode
         PrecisionRateSparse PrecisionRateZero PrecisionRatePoint PrecisionRateEvaluation
         PrecisionRateAdjoin PrecisionRateAdjoinLabels PrecisionRateLimit
         GeoRateLimit GeoRateLimitDistinct GeoRateGrid GeoRateWidthMap
         GeoRateReduce GeoRateReduceMenu GeoRateReduceInteger GeoRateCriterion
         GeoRateUniversal GeoRateSpectral GeoRateForest
         GeoRateCounterSchedule GeoRateCounterEncode GeoRateCounterRun GeoRateCounter
         ModularRank ModularMatrix ModularRankMono ModularRankProduct
         ModularRankSum ModularCutValue ModularPair
         ModularBounds ModularDiagonal ModularGlue ModularMetric ModularPointCut
         ModularInsert ModularInsertLaws ModularCollapse ModularQuotient
         ModularCompact ModularAmplify ModularSeparation ModularSegment
         ModularLine ModularInterval ModularRounding ModularSubdivision
         ModularSeed ModularGrid ModularRankZero ModularSpace
         ModularTwoSpace ModularFlat)
# The full kernel check now covers over 500 files. Schedule independent
# modules together, still compiling every module into a fresh directory.
if [[ "${ATG_LEAN_JOBS:-2}" != 1 ]] && command -v make >/dev/null; then
  sources=()
  for name in "${modules[@]}"; do sources+=("$proofs/$name.lean"); done
  {
    printf 'modules := %s\n' "${modules[*]}"
    cat <<'MAKE'
.PHONY: all $(modules)
all: $(modules)
$(modules):
	@lean -DwarningAsError=true -R "$$proofs" -o "$$out/$@.olean" "$$proofs/$@.lean" > "$$out/$@.log" 2>&1 || { cat "$$out/$@.log"; exit 1; }
MAKE
    awk -v names="${modules[*]}" '
      BEGIN { n = split(names, a); for (i = 1; i <= n; i++) localmod[a[i]] = 1 }
      FNR == 1 { mod = FILENAME; sub(/^.*\//, "", mod); sub(/\.lean$/, "", mod) }
      $1 == "import" && $2 in localmod { print mod ": " $2 }
    ' "${sources[@]}"
  } > "$out/Makefile"
  proofs="$proofs" out="$out" make -f "$out/Makefile" -j "${ATG_LEAN_JOBS:-2}" all
  for name in "${modules[@]}"; do cat "$out/$name.log"; done | tee -a "$out/log"
else
  for name in "${modules[@]}"; do
    lean -DwarningAsError=true -R "$proofs" -o "$out/$name.olean" "$proofs/$name.lean" | tee -a "$out/log"
  done
fi
for path in "${inputs[@]}"; do
  echo "Checking $path"
  lean -DwarningAsError=true "$path" | tee -a "$out/log"
done
if grep -Eq 'sorryAx|Lean.ofReduceBool' "$out/log"; then exit 1; fi

# Audit every theorem, including private declarations and generated lemmas.
# Imported mathlib theorems are traversed only when referenced by a proof.
{
  printf 'import Lean\n'
  printf 'import %s\n' "${modules[@]}"
  printf '\nopen Lean\nrun_cmd do\n  let mods : Array Name := #['
  printf '`%s, ' "${modules[@]}"
  printf ']\n'
  cat <<'LEAN'
  let env ← getEnv
  let mut roots := #[]
  for mod in mods do
    let some idx := env.header.moduleNames.findIdx? (· == mod) | throwError "missing module {mod}"
    for decl in env.header.moduleData[idx]!.constants do
      if let .thmInfo _ := decl then
        roots := roots.push decl.name
  let (_, state) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  logInfo m!"Audited {roots.size} theorem declarations in {mods.size} modules. Axioms {state.axioms}"
LEAN
} > "$out/Audit.lean"
lean -DwarningAsError=true "$out/Audit.lean"

module
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveCohomology
import ComplexGeometry.Divisor.Hypersurface.RestrictionMap
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.Normalization.CompactNormalization
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import ComplexGeometry.LineBundle.Tensor.Local
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic
import ComplexGeometry.Surface.Normalization.SmoothNormalization
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.PicardGroup

/-!
# A boundary map for powers of the normal line
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections} {S : Set X}

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
private theorem projection_zero_of_power
    (d : finrank ℂ E = 2) (hs : s ≠ 0) (hr : F.IsReducedSection s S)
    (hsm : IsSmoothHypersurface ℂ E S) (Y : CompactNormalization E S)
    (r : ℕ) (hpos : 0 < r) (hsec : finrank ℂ (F.power r).sections = 1) :
    moduleCohomologyMap 0 (divisorProjection s (F.power r)) = 0 := by
  let K := F.power r
  let t : K.sections := F.powSection s r
  let w : K.cohomology 0 := K.cohomologyZero.symm t
  have ht : t ≠ 0 := powSection_ne_zero hs r
  have hw : w ≠ 0 := by
    intro h
    apply ht
    have hh := congrArg K.cohomologyZero h
    simpa [w] using hh
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod, d])
  have hd : IsDefiningSection s (range Y.map) := by
    rw [Y.isNormalization.range_eq]
    exact hr.isDefiningSection d hsm
  have he := Y.isNormalization.closedEmbedding_of_smooth hsm
  have hi := fun y ↦ Y.isNormalization.immersion y (hsm.slice _ (Y.isNormalization.mem y))
  have hsec' : finrank ℂ (K.cohomology 0) = 1 := by
    rw [K.cohomologyZero.finrank_eq]
    exact hsec
  have hproj_w : moduleCohomologyMap 0 (divisorProjection s K) w = 0 := by
    apply (hd.divisorCohomologyEquiv K Y.holomorphic he hi 0).injective
    apply (K.pullback Y.holomorphic).cohomologyZero.injective
    rw [map_zero, map_zero, hd.divisorCohomologyEquiv_projection_zero]
    simp only [w, LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    funext y
    change t.val (Y.map y) = 0
    rw [show t.val (Y.map y) = s.val (Y.map y) ^ r from F.powSection_apply s r (Y.map y)]
    rw [(hr.eq_zero_iff (Y.map y)).mpr (Y.mem y), zero_pow hpos.ne']
  ext v
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' w hw).mp hsec' v
  rw [← hc, map_smul, hproj_w, smul_zero, LinearMap.zero_apply]

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
private theorem divisor_finrank_one_of_normal_power
    (d : finrank ℂ E = 2) (hr : F.IsReducedSection s S)
    (hsm : IsSmoothHypersurface ℂ E S) (hS : S.Nonempty) (Y : CompactNormalization E S)
    (r : ℕ) (htriv : ((F.pullback Y.holomorphic).power r).IsTrivial) :
    finrank ℂ (moduleCohomology (divisorModule s (F.power r)) 0) = 1 := by
  let K := F.power r
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod, d])
  have hd : IsDefiningSection s (range Y.map) := by
    rw [Y.isNormalization.range_eq]
    exact hr.isDefiningSection d hsm
  have he := Y.isNormalization.closedEmbedding_of_smooth hsm
  have hi := fun y ↦ Y.isNormalization.immersion y (hsm.slice _ (Y.isNormalization.mem y))
  obtain ⟨x,hx⟩ := hS
  have hx' : x ∈ range Y.map := by rw [Y.isNormalization.range_eq]; exact hx
  obtain ⟨y,hy⟩ := hx'
  let : Nonempty Y.Source := ⟨y⟩
  have hKt : (K.pullback Y.holomorphic).IsTrivial := by
    change ((F.power r).pullback Y.holomorphic).IsTrivial
    rw [pullback_power]
    exact htriv
  rw [(hd.divisorCohomologyEquiv K Y.holomorphic he hi 0).finrank_eq,
    (cohomologyZero _).finrank_eq]
  exact hKt.finrank_eq_one

private theorem homLine_power_cohomology_one
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0)
    (hb : bettiNumber X 2 = 0) (hs : s ≠ 0) (r : ℕ) (hpos : 0 < r) :
    finrank ℂ ((F.homLine (F.power r)).cohomology 1) = 1 := by
  let K := F.power r
  let J := F.power ((r - 1 : ℕ) : ℤ)
  have hpic : (F.homLine K).picardClass = J.picardClass := by
    simp only [K,J,homLine,picardClass_tensor,picardClass_power]
    rw [← zpow_add]
    congr 1
    omega
  obtain ⟨eJ⟩ := (picardClass_eq_iff (F.homLine K) J).mp hpic
  have hJ : finrank ℂ (J.cohomology 1) = 1 :=
    (finrank_power_sections_and_cohomology_one_of_classVII hVII ha hb hs (r - 1)).2
  exact (moduleCohomologyEquiv 1 eJ.moduleIso).finrank_eq.trans hJ

/-- If a positive power of the normal line is trivial, the boundary map
forces the next multiplication map on first cohomology to vanish. -/
theorem IsReducedSection.first_cohomology_map_eq_zero_of_normal_power
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0)
    (hb : bettiNumber X 2 = 0) (hs : s ≠ 0) (hr : F.IsReducedSection s S)
    (hsm : IsSmoothHypersurface ℂ E S) (hS : S.Nonempty) (Y : CompactNormalization E S)
    (r : ℕ) (hpos : 0 < r) (htriv : ((F.pullback Y.holomorphic).power r).IsTrivial) :
    moduleCohomologyMap 1 (contractSection s (F.power r)).moduleMap = 0 := by
  let K := F.power r
  have hsec : finrank ℂ K.sections = 1 :=
    (finrank_power_sections_and_cohomology_one_of_classVII hVII ha hb hs r).1
  have hproj : moduleCohomologyMap 0 (divisorProjection s K) = 0 :=
    projection_zero_of_power hVII.1.dimension hs hr hsm Y r hpos hsec
  have hdiv : finrank ℂ (moduleCohomology (divisorModule s K) 0) = 1 :=
    divisor_finrank_one_of_normal_power hVII.1.dimension hr hsm hS Y r htriv
  have hdom : finrank ℂ ((F.homLine K).cohomology 1) = 1 :=
    homLine_power_cohomology_one hVII ha hb hs r hpos
  let hseq := shortExact_divisorSequence K hr.dense_nonzero
  have hinj : Injective (moduleCohomologyδ hseq 0) :=
    (LinearMap.injective_iff_eq_zero_of_exact (moduleCohomologyMap_exact_δ hseq 0)).mpr hproj
  let : FiniteDimensional ℂ (moduleCohomology (divisorModule s K) 0) :=
    finiteDimensional_divisorModule s K 0
  let : FiniteDimensional ℂ ((F.homLine K).cohomology 1) :=
    (F.homLine K).finiteDimensional_cohomology 1
  have hsurj : Surjective (moduleCohomologyδ hseq 0) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdiv.trans hdom.symm)).mp hinj
  exact (LinearMap.surjective_iff_eq_zero_of_exact (moduleCohomologyδ_exact hseq 0)).mp hsurj

end ComplexGeometry.LineCocycle

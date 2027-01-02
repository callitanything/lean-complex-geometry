module
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CurveRestriction
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations
import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorFrameAlong
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.LineBundle.Cohomology.SerreDuality
import ComplexGeometry.LineBundle.Cohomology.ThreeTermEuler
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.LineBundle.Tensor.Local
import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic
import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
import ComplexGeometry.Surface.Adjunction.DivisorClassEuler
import ComplexGeometry.Surface.AlgebraicDimension.Zero.DivisorVanishing
import ComplexGeometry.Surface.Classification.Table.ClassVIINumerics
import ComplexGeometry.Surface.Divisor.Component.IrreducibleDegreeOne
import ComplexGeometry.Surface.Divisor.Connected.ConnectedReducedDivisor
import ComplexGeometry.Surface.Divisor.Connected.NumericallyConnectedUnit
import ComplexGeometry.Surface.Intersection.Pairing.RationalVanishing

/-!
# The adjoint of two disjoint curves on a class VII surface
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle
open CategoryTheory Opposite
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι κ : Type*} {F : LineCocycle E X ι} (s : F.sections) (K : LineCocycle E X κ)

omit [T2Space X] [CompactSpace X] in
/-- If the ambient line has no sections or first cohomology, the boundary is an isomorphism. -/
theorem finrank_negative_one_eq_divisor_zero (hs : s ≠ 0)
    (h0 : Subsingleton K.sections) (h1 : Subsingleton (K.cohomology 1)) :
    finrank ℂ ((F.homLine K).cohomology 1) =
      finrank ℂ (moduleCohomology (divisorModule s K) 0) := by
  let S := divisorSequence s K
  have hS : S.ShortExact := shortExact_divisorSequence K (dense_nonzero hs)
  let : Subsingleton (K.cohomology 0) := K.cohomologyZero.symm.surjective.subsingleton
  let : Subsingleton (K.cohomology 1) := h1
  have hz0 : moduleCohomologyMap 0 (divisorProjection s K) = 0 := by
    ext v
    rw [Subsingleton.elim v 0,map_zero,LinearMap.zero_apply]
  have hz1 : moduleCohomologyMap 1 (contractSection s K).moduleMap = 0 := by
    ext v
    exact Subsingleton.elim _ _
  have hi := (LinearMap.injective_iff_eq_zero_of_exact (moduleCohomologyMap_exact_δ hS 0)).mpr hz0
  have hj := (LinearMap.surjective_iff_eq_zero_of_exact (moduleCohomologyδ_exact hS 0)).mpr hz1
  exact (LinearEquiv.ofBijective (moduleCohomologyδ hS 0) ⟨hi,hj⟩).finrank_eq.symm

variable {F₁ : LineCocycle E X ι} {F₂ : LineCocycle E X κ}
  {s₁ : F₁.sections} {s₂ : F₂.sections}

/-- Two disjoint reduced irreducible curves give one class in the negative double twist. -/
theorem finrank_two_negative_one_of_classVII
    (hr₁ : F₁.IsReducedSection s₁ {x | s₁.val x = 0})
    (hr₂ : F₂.IsReducedSection s₂ {x | s₂.val x = 0})
    (hi₁ : IsIrreducibleAnalyticSubset E {x | s₁.val x = 0})
    (hi₂ : IsIrreducibleAnalyticSubset E {x | s₂.val x = 0})
    (hd : Disjoint {x | s₁.val x = 0} {x | s₂.val x = 0})
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0)
    (hb : bettiNumber X 2 = 0) :
    finrank ℂ ((F₂.homLine (F₁.power (-1))).cohomology 1) = 1 := by
  let d := hVII.1.dimension
  have hc₁ := hr₁.connected_support_of_irreducible hi₁ d
  have hc₂ := hr₂.connected_support_of_irreducible hi₂ d
  have hs₁ : s₁ ≠ 0 := by
    obtain ⟨x,hx⟩ := hr₁.dense_nonzero.nonempty
    intro h; exact hx (congrFun (congrArg Subtype.val h) x)
  have hs₂ : s₂ ≠ 0 := by
    obtain ⟨x,hx⟩ := hr₂.dense_nonzero.nonempty
    intro h; exact hx (congrFun (congrArg Subtype.val h) x)
  have ha0 : Subsingleton ((F₁.power (-1)).sections) :=
    subsingleton_negative_sections s₁ hs₁ hc₁.nonempty
  have ha1 := (hr₁.restriction_and_adjoint_of_classVII hi₁ hVII ha hb).2.1
  let U : Opens X := ⟨{x | s₁.val x ≠ 0}, F₁.isOpen_nonzero s₁⟩
  have hU : ∀ x, s₂.val x = 0 → x ∈ U := by
    intro x hx hneg
    exact Set.disjoint_left.mp hd hneg hx
  have htriv : (F₁.restrict U).IsTrivial := ⟨F₁.toOpen U s₁, fun x ↦ x.property⟩
  have hnegtriv : ((F₁.power (-1)).restrict U).IsTrivial := by
    change ((F₁.power (-1)).pullback (contMDiff_subtypeVal (U := U))).IsTrivial
    rw [pullback_power]
    exact (F₁.restrict U).isTrivial_power htriv (-1)
  obtain ⟨e⟩ := trivial_divisorModule_of_isTrivial_restrict
    (s := s₂) (K := F₁.power (-1)) hU hnegtriv
  let D := IsCompactDivisor.of_dense hr₂.dense_nonzero
  have hnum := D.isNumericallyConnected_of_reduced d hr₂ hc₂
  have hdim := hnum.finrank_structure D d
  have hp := finrank_negative_one_eq_divisor_zero s₂ (F₁.power (-1)) hs₂ ha0 ha1
  rw [← (moduleCohomologyEquiv 0 e).finrank_eq,hdim] at hp
  exact hp

private theorem arithmeticGenus_eq_one_of_secondBetti_zero
    {μ : Type*} {L : LineCocycle E X μ} {t : L.sections}
    (d : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0) (ht : t ≠ 0) :
    arithmeticGenus t = 1 := by
  have hself : L.intersectionNumber d L = 0 :=
    L.intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero
      (L.rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb) d L
  have hcan : (canonicalLine E X).intersectionNumber d L = 0 :=
    (canonicalLine E X).intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero
      ((canonicalLine E X).rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb) d L
  have h := arithmeticGenus_adjunction_of_ne_zero d ht
  rw [hcan,hself] at h
  omega

/-- The adjoint of the negative double twist has one independent section. -/
theorem finrank_two_adjoint_of_classVII
    (hr₁ : F₁.IsReducedSection s₁ {x | s₁.val x = 0})
    (hr₂ : F₂.IsReducedSection s₂ {x | s₂.val x = 0})
    (hi₁ : IsIrreducibleAnalyticSubset E {x | s₁.val x = 0})
    (hi₂ : IsIrreducibleAnalyticSubset E {x | s₂.val x = 0})
    (hd : Disjoint {x | s₁.val x = 0} {x | s₂.val x = 0})
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0)
    (hb : bettiNumber X 2 = 0) :
    finrank ℂ (((F₂.homLine (F₁.power (-1))).homLine (canonicalLine E X)).sections) = 1 := by
  let d := hVII.1.dimension
  let A := F₂.homLine (F₁.power (-1))
  have hs₁ : s₁ ≠ 0 := by
    obtain ⟨x,hx⟩ := hr₁.dense_nonzero.nonempty
    intro h; exact hx (congrFun (congrArg Subtype.val h) x)
  have hs₂ : s₂ ≠ 0 := by
    obtain ⟨x,hx⟩ := hr₂.dense_nonzero.nonempty
    intro h; exact hx (congrFun (congrArg Subtype.val h) x)
  have hc₁ := hr₁.connected_support_of_irreducible hi₁ d
  have ht : Subsingleton ((F₁.power (-1)).sections) :=
    subsingleton_negative_sections s₁ hs₁ hc₁.nonempty
  have hA0 : Subsingleton A.sections := by
    apply not_nontrivial_iff_subsingleton.mp
    intro h
    let := h
    obtain ⟨u,hu⟩ := exists_ne (0 : A.sections)
    have hne : (F₂.tensorHomIso (F₁.power (-1))).sectionsEquivComplex
        (F₂.tensorSections A s₂ u) ≠ 0 :=
      (map_ne_zero_iff (F₂.tensorHomIso (F₁.power (-1))).sectionsEquivComplex
        (F₂.tensorHomIso (F₁.power (-1))).sectionsEquivComplex.injective).mpr
          (tensorSections_ne_zero hs₂ hu)
    exact hne (ht.elim _ _)
  have hgen₁ := arithmeticGenus_eq_one_of_secondBetti_zero d hb hs₁
  have hgen₂ := arithmeticGenus_eq_one_of_secondBetti_zero d hb hs₂
  have hχ : structureEulerChar E X = 0 := hVII.irregularity_and_euler.2.2
  have hχneg : (F₁.power (-1)).holomorphicEulerChar = 0 := by
    have h := arithmeticGenus_eq_of_ne_zero hs₁
    rw [hgen₁,hχ] at h
    omega
  have hinter : (F₁.power (-1)).intersectionNumber d F₂ = 0 :=
    (F₁.power (-1)).intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero
      ((F₁.power (-1)).rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb) d F₂
  have hχA : A.holomorphicEulerChar = 0 := by
    rw [show A = F₂.homLine (F₁.power (-1)) from rfl,
      holomorphicEulerChar_sub_divisor d (F₁.power (-1)) (dense_nonzero hs₂),
      hχneg,hinter,hgen₂]
    ring
  have hA1 : finrank ℂ (A.cohomology 1) = 1 :=
    finrank_two_negative_one_of_classVII hr₁ hr₂ hi₁ hi₂ hd hVII ha hb
  have hhigh : ∀ q, 3 ≤ q → Subsingleton (A.cohomology q) := by
    intro q hq
    exact A.subsingleton_cohomology_of_finrank_lt (by omega)
  let := hA0
  have hthree := A.holomorphicEulerChar_three_terms hhigh
  have hz : finrank ℂ A.sections = 0 := finrank_zero_of_subsingleton
  rw [hχA,hz,hA1] at hthree
  have hdual := A.finrank_top_cohomology
  rw [d] at hdual
  change finrank ℂ (A.homLine (canonicalLine E X)).sections = 1
  norm_num at hthree
  omega

end ComplexGeometry.LineCocycle

module

public import ComplexGeometryHRR.ConjugateBundle
public import ComplexGeometryHRR.ToddSeries
public import AtiyahSinger.Topology.LineCharacteristicClasses
public import AtiyahSinger.Topology.LineFirstChernComparison

@[expose] public section

/-! Conjugation reverses the sign of the normalized root of an actual line. -/

noncomputable section
namespace IndexInterop.Bar
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle

universe u
variable {X : Type u} [TopologicalSpace X]
  (E : X → Type u) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  (h : ContinuousHermitianMetric E)
  (hb : ContinuousHermitianMetric (fun x ↦ Bar (E x)))

theorem first_chern (hr : ∀ x, Module.finrank ℂ (E x) = 1) :
    globalChernClass (fun x ↦ Bar (E x)) hb 1 = -globalChernClass E h 1 := by
  rw [globalChernClass_one_eq_firstChernClass_of_finrank_eq_one _ hb (line E hr),
    globalChernClass_one_eq_firstChernClass_of_finrank_eq_one _ h hr]
  let : ∀ x, NormedAddCommGroup (E x) := h.fiberNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := h.fiberInnerProductSpace
  let : ∀ x, NormedAddCommGroup (Bar (E x)) := hb.fiberNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (Bar (E x)) := hb.fiberInnerProductSpace
  have eq := firstChernClass_eq_neg_of_conjugateLinearEquiv E hr
    (F := fun x ↦ Bar (E x)) (line E hr) (fun x ↦ conjugate (E x)) (continuous_conjugate E)
  exact neg_eq_iff_eq_neg.mp eq.symm

theorem negative_root (a : singularCohomology ℚ X 2) (k : ℕ) :
    singularCohomologyDegreeTwoPow ℚ X (-a) k =
      (-1 : ℚ) ^ k • singularCohomologyDegreeTwoPow ℚ X a k := by
  apply singularEvenCohomologyOf_injective ℚ X k
  rw [map_smul, singularEvenCohomologyOf_degreeTwoPow, singularEvenCohomologyOf_degreeTwoPow,
    map_neg, Algebra.smul_def, map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]

theorem inverse_line (hr : ∀ x, Module.finrank ℂ (E x) = 1) (j : ℕ) :
    inverseToddClassComponent (fun x ↦ Bar (E x)) hb j =
      (-1 : ℚ) ^ j • inverseToddClassComponent E h j := by
  rw [inverseToddClassComponent_eq_pow_of_finrank_eq_one _ hb (line E hr),
    inverseToddClassComponent_eq_pow_of_finrank_eq_one _ h hr,
    first_chern E h hb hr, map_neg]
  let a : singularCohomology ℚ X 2 := singularCohomologyRationalization X 2 (globalChernClass E h 1)
  let t : ℚ := (-1) ^ j / (j + 1).factorial
  change t • singularCohomologyDegreeTwoPow ℚ X (-a) j =
    (-1 : ℚ) ^ j • t • singularCohomologyDegreeTwoPow ℚ X a j
  rw [negative_root, smul_comm]

theorem series_line (hr : ∀ x, Module.finrank ℂ (E x) = 1) :
    series (inverseToddClassComponent (fun x ↦ Bar (E x)) hb) =
      PowerSeries.rescale (-1) (series (inverseToddClassComponent E h)) := by
  rw [show inverseToddClassComponent (fun x ↦ Bar (E x)) hb =
    (fun j ↦ (-1 : ℚ) ^ (0 + j) • inverseToddClassComponent E h j) from by
      funext j
      simpa only [zero_add] using inverse_line E h hb hr j, series_sign]
  simp

end IndexInterop.Bar

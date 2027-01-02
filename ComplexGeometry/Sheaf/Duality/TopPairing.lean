module

public import ComplexGeometry.Sheaf.Duality.TopTrace
import ComplexGeometry.Sheaf.Duality.Cup
public import ComplexGeometry.Sheaf.HolomorphicForm.CanonicalCoefficients
public import ComplexGeometry.Sheaf.Cohomology.Cup.Basic
public import ComplexGeometry.Sheaf.Module.Hom.Evaluation

/-!
# Serre pairing with values in top forms

On a compact Hausdorff complex manifold, the cup product followed by evaluation and
integration gives a coordinate-free pairing. The module has local frames of
fixed finite rank. The order of the forms agrees with Demailly VI (7.3) and Huybrechts §4.1.
The duality equivalence has the direction in Huybrechts 4.1.16. The model and manifold
lie in `Type` as required by the sheaf of holomorphic forms and the top-form trace.
-/

public noncomputable section

open ComplexGeometry ComplexGeometry.ANNSComparison HolomorphicModule
open CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace ComplexGeometry.SerreDuality

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M] {n : ℕ} (d : Module.finrank ℂ E = n)
  (N : SheafOfModules.{0} (holomorphicStructureSheaf E M)) {r : ℕ} (hf : HasLocalFrames N r)

/-- The cup product followed by evaluation and integration, on a compact Hausdorff
complex manifold. Local frames supply the exactness needed for the cup product. -/
def topPairing {q l : ℕ} (h : q + l = n) : moduleCohomology N q →ₗ[ℂ]
    moduleCohomology (HolomorphicForm.coefficientSheaf n (moduleDual N)) l →ₗ[ℂ] ℂ := by
  letI := hf.isTensorExact
  exact (moduleCup h).compr₂ ((topTrace E M d).comp
    (moduleCohomologyMap n (dualEvaluation N (HolomorphicForm.moduleSheaf E M n))))

/-- The pairing is the cup product followed by evaluation and the top-form trace. -/
theorem topPairing_eq_cup {q l : ℕ} (h : q + l = n) (x : moduleCohomology N q)
    (y : moduleCohomology (HolomorphicForm.coefficientSheaf n (moduleDual N)) l) :
    topPairing E M d N hf h x y =
      topTrace E M d (moduleCohomologyMap n
        (dualEvaluation N (HolomorphicForm.moduleSheaf E M n))
        (@moduleCup E _ _ M _ _ _ _ q l n hf.isTensorExact h x y)) := by
  unfold topPairing
  rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M] in
private theorem evaluation_natural
    (P Q : SheafOfModules.{0} (holomorphicStructureSheaf E M)) (j : P ⟶ Q) :
    moduleTensorMap (𝟙 N) (moduleTensorMap j (𝟙 (moduleDual N))) ≫ dualEvaluation N Q =
      dualEvaluation N P ≫ j := by
  refine moduleTensor_triple_ext_right fun U a b u ↦ ?_
  change (dualEvaluation N Q).val.app (op U)
      ((moduleTensorMap (𝟙 N) (moduleTensorMap j (𝟙 (moduleDual N)))).val.app (op U)
        (sectionTensor a (sectionTensor b u))) =
    j.val.app (op U) ((dualEvaluation N P).val.app (op U) (sectionTensor a (sectionTensor b u)))
  rw [moduleTensorMap_sectionTensor, moduleTensorMap_sectionTensor,
    dualEvaluation_sectionTensor, dualEvaluation_sectionTensor]
  exact (map_smul (j.val.app (op U)).hom _ _).symm

/-- After identifying top forms with the canonical line in any linear coordinates,
the pairing agrees with the original Serre pairing without an extra sign. -/
private theorem topPairing_eq_serrePairing_aux {q l : ℕ} (h : q + l = n)
    (e : E ≃L[ℂ] (Fin n → ℂ)) (x : moduleCohomology N q)
    (y : moduleCohomology (HolomorphicForm.coefficientSheaf n (moduleDual N)) l) :
    topPairing E M d N hf h x y =
      serrePairing E M e N hf h x
        (moduleCohomologyMap l (moduleTensorMap
          (HolomorphicForm.topIso M (coordinateBasis e)).hom (𝟙 (moduleDual N))) y) := by
  let := hf.isTensorExact
  rw [serrePairing_eq_cup, moduleCup_map_right, ← moduleCohomologyMap_comp,
    evaluation_natural, moduleCohomologyMap_comp]
  rw [topPairing_eq_cup, topTrace_eq_canonicalTrace]

/-- Identifying top forms with the canonical line in any linear coordinates makes the
pairing equal to the original Serre pairing without an extra sign. Finite-dimensionality
is required by both pairings. -/
theorem topPairing_eq_serrePairing {q l : ℕ} (h : q + l = n)
    (e : E ≃L[ℂ] (Fin n → ℂ)) (x : moduleCohomology N q)
    (y : moduleCohomology (HolomorphicForm.coefficientSheaf n (moduleDual N)) l) :
    topPairing E M (e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ)) N hf h x y =
      serrePairing E M e N hf h x
        (moduleCohomologyEquiv l
          (HolomorphicForm.coefficientTopIso (coordinateBasis e) (moduleDual N)) y) :=
  topPairing_eq_serrePairing_aux E M _ N hf h e x y

/-- The top-form pairing is perfect for a locally free module on a compact
Hausdorff complex manifold. -/
theorem topPairing_isPerfPair {q l : ℕ} (h : q + l = n) :
    (topPairing E M d N hf h).IsPerfPair := by
  let e : E ≃L[ℂ] (Fin n → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  let J := moduleCohomologyEquiv l (moduleTensorIso
    (HolomorphicForm.topIso M (coordinateBasis e)) (Iso.refl (moduleDual N)))
  let : (serrePairing E M e N hf h).IsPerfPair := isPerfPair_serrePairing E M e N hf h
  have hpair : topPairing E M d N hf h =
      (serrePairing E M e N hf h).compl₁₂ (LinearEquiv.refl ℂ _).toLinearMap J.toLinearMap := by
    ext x y
    exact topPairing_eq_serrePairing_aux E M d N hf h e x y
  rw [hpair]
  infer_instance

/-- Serre duality as the linear equivalence induced by the top-form pairing. -/
def topDualityEquiv {q l : ℕ} (h : q + l = n) : moduleCohomology N q ≃ₗ[ℂ]
    Module.Dual ℂ (moduleCohomology (HolomorphicForm.coefficientSheaf n (moduleDual N)) l) := by
  let := topPairing_isPerfPair E M d N hf h
  exact (topPairing E M d N hf h).toPerfPair

/-- The duality equivalence acts by the top-form pairing. -/
theorem topDualityEquiv_apply {q l : ℕ} (h : q + l = n) (x : moduleCohomology N q)
    (y : moduleCohomology (HolomorphicForm.coefficientSheaf n (moduleDual N)) l) :
    topDualityEquiv E M d N hf h x y = topPairing E M d N hf h x y := by
  unfold topDualityEquiv
  rfl

/-- The older duality uses the opposite order of forms and differs by $(-1)^q$. -/
theorem topDualityEquiv_eq_serreDualityEquiv {q l : ℕ} (h : q + l = n)
    (e : E ≃L[ℂ] (Fin n → ℂ)) (x : moduleCohomology N q)
    (y : moduleCohomology (HolomorphicForm.coefficientSheaf n (moduleDual N)) l) :
    topDualityEquiv E M (e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ)) N hf h x y =
      (-1 : ℂ) ^ q * serreDualityEquiv E M e N hf h x
        (moduleCohomologyEquiv l
          (HolomorphicForm.coefficientTopIso (coordinateBasis e) (moduleDual N)) y) := by
  rw [topDualityEquiv_apply, topPairing_eq_serrePairing, serrePairing_apply]

/-- The top-form pairing does not depend on the choice or rank of local frames. -/
theorem topPairing_eq_of_frames {r' : ℕ} (hf' : HasLocalFrames N r') {q l : ℕ}
    (h : q + l = n) : topPairing E M d N hf h = topPairing E M d N hf' h := by
  ext x y
  rw [topPairing_eq_cup, topPairing_eq_cup]

/-- The duality equivalence is independent of the choice and rank of local frames. -/
theorem topDualityEquiv_eq_of_frames {r' : ℕ} (hf' : HasLocalFrames N r') {q l : ℕ}
    (h : q + l = n) : topDualityEquiv E M d N hf h = topDualityEquiv E M d N hf' h := by
  ext x y
  rw [topDualityEquiv_apply, topDualityEquiv_apply, topPairing_eq_of_frames E M d N hf hf']

end ComplexGeometry.SerreDuality

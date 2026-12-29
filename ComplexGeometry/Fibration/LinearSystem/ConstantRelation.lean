module

public import ComplexGeometry.Fibration.LinearSystem.Relation
public import ComplexGeometry.LineBundle.Section.Trivial
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Relations whose last coefficient never vanishes
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {ι ν I : Type*} {κ : Type*} [Fintype I] {L : LineCocycle E X ι} {A : LineCocycle ℂ B κ}
  {s : I → L.sections}
  {H : LineCocycle ℂ B ν} {t : ((H.pullback hp).tensor L).sections}
  {w : I → (A.tensor H).sections} {a : A.sections}

theorem exists_tensor_of_constant_relation
    (he : relationMap hp A s t (w,a) = 0) (ha : ∀ z, a.val z ≠ 0)
    {u : H.sections} (hu : u ≠ 0) (hH : finrank ℂ H.sections = 1) :
    ∃ v : L.sections, (H.pullback hp).tensorSections L (H.pullbackSections hp u) v = t := by
  obtain ⟨g⟩ := A.isTrivial_iff_iso.mp ⟨a,ha⟩
  let e : H.Iso (A.tensor H) := H.trivialTensor.symm.trans (g.tensor (Iso.refl H))
  have h₁ := e.sectionsEquivComplex.finrank_eq.symm.trans hH
  have hn : A.tensorSections H a u ≠ 0 := by
    intro hz
    apply hu
    apply Subtype.ext
    funext z
    exact (mul_eq_zero.mp (congrFun (congrArg Subtype.val hz) z)).resolve_left (ha z)
  choose c hc using fun i ↦ (finrank_eq_one_iff_of_ne_zero' _ hn).mp h₁ (w i)
  refine ⟨∑ i, c i • s i,?_⟩
  apply Subtype.ext
  funext x
  have hv := (relationMap_eq_zero_iff hp A s t w a).mp he x
  apply mul_left_cancel₀ (ha (p x))
  rw [← hv]
  simp only [← hc,tensorSections_apply,pullbackSections_apply,Submodule.coe_sum,
    Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end ComplexGeometry.LineCocycle

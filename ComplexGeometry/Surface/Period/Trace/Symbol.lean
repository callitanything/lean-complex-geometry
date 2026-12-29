module

public import ComplexGeometry.Surface.Period.Trace.Sections
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Section

/-!
# Computing the principal symbol of the trace operator
-/

@[expose] public noncomputable section

open Complex Module Filter Function Set TopologicalSpace TauCeti
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison

open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace ComplexGeometry.SurfaceAnalysis.Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "J" => 𝓘(ℝ,E)

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

variable {U : M → Opens M} {z w : A (holomorphicAdditiveSheaf E M) U 1}
local notation "C" => 𝓘(ℝ,ℂ)
variable [T2Space M]

variable [CompactSpace M] {ι : Type} [Fintype ι] (e : ι → M → E)

local notation "Smooth" => C^∞⟮J, M; ℝ⟯
variable (v : ι → FieldSection E M)

variable {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace Y] [ChartedSpace V Y]
  [IsManifold 𝓘(ℝ,V) ∞ Y] [T2Space Y]
local notation "J'" => 𝓘(ℝ,V)
local notation "Fy" => C^∞⟮J', Y; ℝ⟯
local notation "Sec" => Cₛ^∞⟮J'; ℝ, Bundle.Trivial Y ℝ⟯

variable (φ : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,E) Y M ∞)

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ, V) ∞ Y] [T2Space Y] [T2Space M] [CompactSpace M] in
theorem section_differential :
    scalarSection v φ ∈ differentialOperators ℝ Fy Sec Sec 2 := by
  refine mem_differentialOperators_succ_iff.mpr fun f ↦
    mem_differentialOperators_succ_iff.mpr fun g ↦
    mem_differentialOperators_zero_iff.mpr fun b h ↦ ?_
  ext y
  rw [section_comm, ContMDiffSection.smul_apply, ContMDiffSection.smul_apply,section_comm]
  change _ * (b y * (h y : ℝ)) = b y * (_ * h y)
  ring

omit [T2Space M] [CompactSpace M] in
theorem gradPair_pos (hspan : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (values v i x) = 0) → l = 0)
    {x : M} {ξ : E →L[ℝ] ℝ} (hξ : ξ ≠ 0) : 0 < gradPair (values v) x ξ ξ := by
  have h : ¬∀ i, ξ (values v i x) = 0 := fun he ↦
    hξ (ContinuousLinearMap.ext fun w ↦ LinearMap.congr_fun (hspan x ξ.toLinearMap he) w)
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Finset.sum_pos' (fun k _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    ⟨i,Finset.mem_univ i, add_pos_of_pos_of_nonneg (mul_self_pos.mpr hi) (mul_self_nonneg _)⟩

def bundledScalar : differentialOperators ℝ Fy Sec Sec 2 :=
  ⟨scalarSection v φ, section_differential v φ⟩

omit [T2Space M] [CompactSpace M] in
theorem scalar_symbol {y : Y} (hy : (J').IsInteriorPoint y) (f : Fy) (s : Sec) :
    (sectionPrincipalSymbol J' hy (bundledScalar v φ) (mvfderiv J' f y) (s y) : ℝ) =
    - gradPair (values v) (φ y) (mvfderiv J (pushF φ f) (φ y)) (mvfderiv J (pushF φ f) (φ y))
      * (s y : ℝ) := by
  rw [sectionPrincipalSymbol_mvfderiv,pow_two, mul_apply_eq_comp]
  change ((Nat.factorial 2 : ℕ) : ℝ)⁻¹ * (smulCommutator ℝ f
    (smulCommutator ℝ f (scalarSection v φ)) s y : ℝ) = _
  rw [section_comm]
  norm_num [Nat.factorial]
  ring

end ComplexGeometry.SurfaceAnalysis.Potentials

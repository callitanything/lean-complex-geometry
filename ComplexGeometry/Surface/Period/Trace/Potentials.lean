module

public import ComplexGeometry.Surface.Period.Trace.Criterion
public import ComplexGeometry.Surface.Period.Potential.CochainDerivative
import ComplexGeometry.Surface.Period.Potential.ClosedCurvature
import ComplexGeometry.Surface.Period.Potential.Curvature
import ComplexGeometry.Surface.Period.Potential.LocalComparison
import ComplexGeometry.Surface.Period.Potential.RealDC

/-!
# From trace equations to local potentials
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

def TraceSolves (e : ι → M → E) (β γ : RoughForm J M ℝ 2) : Prop :=
  ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∃ u : M → ℝ, ContMDiff J 𝓘(ℝ) ∞ u ∧
    formTrace e (a • β + b • γ + (2 : ℝ) • ddbarForm E u) = 0

theorem potential_of_trace (h : finrank ℂ E = 2)
    (hspan : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (e i x) = 0) → l = 0)
    {s : ImSplit z} {t : ImSplit w} (hU : iSup U = ⊤)
    {β : RoughForm J M ℝ 2} {ξ : SmoothForm J M ℝ 1}
    (hs : Attached s β) (ht : Attached t (mextDeriv ξ.val))
    (hk : (∃ η : SmoothForm J M ℝ 1, β = mextDeriv η.val) ∨
      ∀ a : ℝ, surfaceSquare E (a • β) = 0)
    (hp : TraceSolves e β (mextDeriv ξ.val)) :
    HasImaginaryPrimitiveCombination z w := by
  obtain ⟨a,b,hab,u,hu,he⟩ := hp
  refine (localPotential_iff s t).mpr ⟨a,b,hab,local_potential_of_ddbar hU hs ht hu ?_⟩
  obtain ⟨δ,-,hd⟩ := exists_real_dC hu
  obtain ⟨hb,hc,hi⟩ := hs.regularity hU
  obtain ⟨-,-,hj⟩ := ht.regularity hU
  have hv := invariant_combo (β:=a • β + b • mextDeriv ξ.val) (γ:=ddbarForm E u)
    1 2 (invariant_combo a b hi hj) (fun x ↦ ddbarForm_apply_I_smul _ x)
  rw [one_smul] at hv
  rcases hk with ⟨η,rfl⟩|hk
  · refine trace_zero_of_exact e h hspan (a • η + b • ξ + δ) ?_ hv he
    rw [← hd]
    simp only [← mextDerivₗ_apply,map_add,map_smul]
    rfl
  · refine trace_zero_of_sum e h hspan (b • ξ + δ) (hb.smul a)
      (by rw [mextDeriv_smul,hc,smul_zero]) (hk a) ?_ hv he
    rw [add_assoc,add_comm (a • β),← hd,← mextDerivₗ_apply,← mextDerivₗ_apply,← mextDerivₗ_apply,
      map_add,map_smul]
    rfl

end ComplexGeometry.SurfaceAnalysis.Potentials

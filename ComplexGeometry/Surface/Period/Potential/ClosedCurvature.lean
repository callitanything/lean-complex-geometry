module

public import ComplexGeometry.Surface.Period.Potential.CochainDerivative
public import ComplexGeometry.Surface.Period.Pointwise.Volume
public import ComplexGeometry.Surface.Period.Potential.SquaredNorm
import ComplexGeometry.Surface.Period.Potential.SmoothExtension
import ComplexGeometry.Surface.Period.Potential.SquareForm
import TauCeti.Geometry.Manifold.DifferentialForm.Squared

/-!
# Closed two-forms attached to a splitting
-/

@[expose] public noncomputable section

open Complex Module Filter Function Set TopologicalSpace TauCeti
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open TauCeti.SmoothAlmostComplexStructure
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

theorem Attached.local_form {s : ImSplit z} {β : RoughForm J M ℝ 2}
    (h : Attached s β) {i x : M} (hi : x ∈ U i) :
    ∃ η : SmoothForm J M ℝ 1, ∀ᶠ y in 𝓝 x,
      (∀ v : E, η.val y ![v] = defect E (s.f i) y v) ∧
      mextDeriv η.val y = β y := by
  obtain ⟨η,he⟩ := s.local_defect hi
  refine ⟨η,?_⟩
  filter_upwards [he,(U i).isOpen.eventually_mem hi] with y hy hiy
  exact ⟨hy.1,hy.2.trans (h i y hiy).symm⟩

theorem Attached.regularity {s : ImSplit z} {β : RoughForm J M ℝ 2}
    (h : Attached s β) (hU : iSup U = ⊤) :
    IsSmoothForm J ∞ β ∧ mextDeriv β = 0 ∧ ∀ x, Invariant (E:=E) (β x) := by
  have hc (x : M) : ∃ i, x ∈ U i := Opens.mem_iSup.mp (by rw [hU]; trivial)
  refine ⟨smooth_form_of_local ?_,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := hc x
    obtain ⟨η,hη⟩ := h.local_form hi
    refine ⟨mextDerivₗ J 1 η,?_⟩
    rw [mextDerivₗ_apply]
    exact hη.mono fun y hy ↦ hy.2.symm
  · funext x
    obtain ⟨i,hi⟩ := hc x
    obtain ⟨η,hη⟩ := h.local_form hi
    have hh : ∀ᶠ y in 𝓝 x, β y = mextDeriv η.val y := hη.mono fun y hy ↦ hy.2.symm
    have hz : mextDerivₗ J 2 (mextDerivₗ J 1 η) = 0 := by
      change (mextDerivₗ J 2 ∘ₗ mextDerivₗ J 1) η = _
      rw [mextDerivₗ_comp_mextDerivₗ,LinearMap.zero_apply]
    rw [mextDeriv_congr_of_eventuallyEq hh,← mextDerivₗ_apply,← mextDerivₗ_apply,hz]
    rfl
  · intro x v w
    obtain ⟨i,hi⟩ := hc x
    rw [h i x hi]
    change (-2 : ℝ) • ddbarForm E _ x ![I • v,I • w] =
      (-2 : ℝ) • ddbarForm E _ x ![v,w]
    rw [ddbarForm_apply_I_smul]

omit [T2Space M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem square_attached (S : SquareData E U) (hU : iSup U = ⊤)
    (s : ImSplit z) (he : s.f = (fun i ↦ pair 0 (sqHalf (S.G i)))) :
    ∃ β : RoughForm J M ℝ 2, Attached s β ∧ ∀ a : ℝ, surfaceSquare E (a • β) = 0 := by
  obtain ⟨σ,hσ,hs,-⟩ := S.form hU
  refine ⟨(-2 : ℝ) • σ,?_,fun a ↦ ?_⟩
  · intro i x hi
    rw [Pi.smul_apply,hσ i x hi,he]
    rfl
  · rw [smul_smul]
    apply hs

end ComplexGeometry.SurfaceAnalysis.Potentials

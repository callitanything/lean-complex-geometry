module

import ComplexGeometry.Surface.Period.Potential.LocalDefect
public import ComplexGeometry.Surface.Period.Potential.LocalPotential
public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Basic
import ComplexGeometry.Surface.Period.Potential.SmoothExtension

/-!
# Differentiating a smooth splitting on overlaps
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

theorem ImSplit.local_defect (s : ImSplit z) {i x : M} (hi : x ∈ U i) :
    ∃ η : SmoothForm J M ℝ 1,
      ∀ᶠ y in 𝓝 x, (∀ v : E, η.val y ![v] = defect E (s.f i) y v) ∧
        mextDeriv η.val y = (-2 : ℝ) • ddbarForm E (imCLM ∘ s.f i) y := by
  refine defect_local ?_
  filter_upwards [(U i).isOpen.eventually_mem hi] with y hy
  exact s.smooth i y hy

def Attached (s : ImSplit z) (β : RoughForm J M ℝ 2) : Prop :=
  ∀ i x, x ∈ U i → β x = (-2 : ℝ) • ddbarForm E (imCLM ∘ s.f i) x

theorem Split.global_defect (s : Split z) (hU : iSup U = ⊤) :
    ∃ η : SmoothForm J M ℝ 1,
      (∀ i x, x ∈ U i → ∀ v : E, η.val x ![v] = defect E (s.f i) x v) ∧
      Attached s.toIm (mextDeriv η.val) := by
  have hc (x : M) : ∃ i, x ∈ U i := Opens.mem_iSup.mp (by rw [hU]; trivial)
  choose j hj using hc
  choose τ hτ using fun x ↦ s.toIm.local_defect (hj x)
  let α : RoughForm J M ℝ 1 := fun x ↦ (τ x).val x
  have ha (i x : M) (hi : x ∈ U i) (v : E) : α x ![v] = defect E (s.f i) x v := by
    rw [← s.agree (hj x) hi]
    exact (hτ x).self_of_nhds.1 v
  have hloc (i x : M) (hi : x ∈ U i) :
      ∃ θ : SmoothForm J M ℝ 1, (∀ᶠ y in 𝓝 x, α y = θ.val y) ∧
        mextDeriv θ.val x = (-2 : ℝ) • ddbarForm E (imCLM ∘ s.f i) x := by
    obtain ⟨θ, ht⟩ := s.toIm.local_defect hi
    refine ⟨θ,?_,ht.self_of_nhds.2⟩
    filter_upwards [ht,(U i).isOpen.eventually_mem hi] with y hy hm
    ext v
    have hv : v = ![v 0] := by funext k; fin_cases k; rfl
    rw [hv,ha i y hm,hy.1]
    rfl
  have hsm : IsSmoothForm J ∞ α := by
    apply smooth_form_of_local
    intro x
    obtain ⟨θ,ht,_⟩ := hloc _ x (hj x)
    exact ⟨θ,ht⟩
  refine ⟨⟨α,hsm.mem_smoothBundleForms⟩,ha,?_⟩
  intro i x hi
  obtain ⟨θ,ht,he⟩ := hloc i x hi
  exact (mextDeriv_congr_of_eventuallyEq ht).trans he

end ComplexGeometry.SurfaceAnalysis.Potentials

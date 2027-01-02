module

public import ComplexGeometry.Surface.Period.Potential.LocalPotential
import ComplexGeometry.Sheaf.Comparison.Real.ImaginaryLift
public import ComplexGeometry.Sheaf.Comparison.Real.CechScalar
public import ComplexGeometry.Sheaf.Comparison.Real.RealPeriodImage

/-!
# Rescaling a local potential
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace Filter Function Set
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology ContDiff Manifold
open ComplexGeometry

namespace ComplexGeometry.SurfaceAnalysis
namespace Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {ι : Type} {U : ι → Opens M}

set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

local notation "J" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℝ,ℂ)
variable {U : M → Opens M} {z w : A (holomorphicAdditiveSheaf E M) U 1}

theorem scalar_of_localPotential [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E]
    (hu' : iSup U = ⊤)
    (hw : d (holomorphicAdditiveSheaf E M) U 1 w = 0)
    (hn : holomorphicCechClass hu' hw ∉ realPeriodImage E M 1)
    {t : ImSplit w} {b : ℝ} (h : LocalPotential t t 0 b) : b = 0 := by
  let a : ℝ := 0
  let s := t
  obtain ⟨u,hu,hx⟩ := h
  choose j hj hrr using hx
  choose r hr using hrr
  have hp (x : M) : ∃ W : Opens M, x ∈ W ∧ W ≤ U (j x) ∧
      ∀ y ∈ W, ContMDiffAt J 𝓘(ℝ) ∞ (r x) y ∧
        ∀ v : E, (a • defect E (s.f (j x)) y + b • defect E (t.f (j x)) y) v =
          derivReal E u y (Complex.I • v) - derivReal E (r x) y v := by
    obtain ⟨B,hB,ho,hx⟩ := mem_nhds_iff.mp (((U (j x)).isOpen.eventually_mem (hj x)).and (hr x))
    exact ⟨⟨B,ho⟩,hx,fun _ h ↦ (hB h).1, fun _ h ↦ (hB h).2⟩
  choose V hV hle hv using hp
  have hc : iSup V = ⊤ := top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hV x⟩)
  let F (i : M) := (a • s.f (j i) + b • t.f (j i)) - pair (r i) u
  have hm (i : M) : MDifferentiableOn 𝓘(ℂ,E) 𝓘(ℂ) (F i) (V i : Set M) := by
    intro y hy
    have hi := hle i hy
    obtain ⟨hder,he⟩ := hv i y hy
    have hd := s.smooth_linear t a b hi
    have hp := smooth_pair hder (hu y)
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply mdifferentiable_of_zero (f := F i) (hd.sub hp)
    unfold F
    rw [defect_sub hd hp,defect_linear a b (s.smooth _ _ hi) (t.smooth _ _ hi),sub_eq_zero]
    funext v
    exact (he v).trans (defect_pair hder (hu y) v).symm
  let g : ∀ i, HolomorphicFunction E (V i) := fun i ↦
    ⟨fun x ↦ F i x,fun x ↦ contMDiffAt_subtype_iff.mpr
      (((hm i).contMDiffOn (V i).isOpen x x.property).contMDiffAt
        ((V i).isOpen.mem_nhds x.property))⟩
  refine eq_zero_of_imaginary_primitive_of_nonreal hu' hw hn b V hc j hle g ?_
  intro W i k hi hk v
  have ha : a = 0 := rfl
  rw [← zero_add ((b : ℂ) * _), ← zero_mul ((holomorphicEdge w _ _ (hi.trans (hle i)) (hk.trans (hle k))) v), ← Complex.ofReal_zero, ← ha]
  unfold holomorphicEdge
  rw [← value_eq w (j i) (j k) (hi.trans (hle i)) (hk.trans (hle k)) v,
    ← s.sub_linear t a b (hle i (hi v.property)) (hle k (hk v.property))]
  change _ = (F k v - F i v).im
  have hpair (n : M) : (pair (r n) u v).im = u v := rfl
  simp only [F,Pi.sub_apply,Complex.sub_im,hpair]
  ring

end Potentials
end ComplexGeometry.SurfaceAnalysis

module

public import ComplexGeometry.Surface.Period.Potential.LinearCombination
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction

/-!
# Gluing potentials from local imaginary parts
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

theorem glue_imaginary {V : M → Opens M} (hv : iSup V = ⊤) (F : M → M → ℂ)
    (hs : ∀ i x, x ∈ V i → ContMDiffAt J C ∞ (F i) x)
    (he : ∀ i j x, x ∈ V i → x ∈ V j → (F i x).im = (F j x).im) :
    ∃ u : M → ℝ, ContMDiff J 𝓘(ℝ) ∞ u ∧
      ∀ i x, x ∈ V i → F i x = pair (Complex.re ∘ F i) u x := by
  have hc (x : M) : ∃ i, x ∈ V i := Opens.mem_iSup.mp (by rw [hv]; trivial)
  choose j hj using hc
  let u (y : M) := (F (j y) y).im
  refine ⟨u,?_,?_⟩
  · intro x
    apply (Complex.imCLM.contMDiff.contMDiffAt.comp x (hs (j x) x (hj x))).congr_of_eventuallyEq
    filter_upwards [(V (j x)).isOpen.eventually_mem (hj x)] with y hy
    exact he _ _ _ (hj y) hy
  · intro i x hx
    exact Complex.ext rfl (he _ _ _ hx (hj x))

theorem local_extension (V : Opens M) (g : HolomorphicFunction E V) :
    ∃ G : M → ℂ, (∀ x, x ∈ V → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ G x) ∧ ∀ y : V, G y = g y := by
  classical
  let G (x : M) := if h : x ∈ V then g ⟨x,h⟩ else 0
  have h (y : V) : G y = g y := by simp only [G,dite_eq_left y.property]
  refine ⟨G,?_,h⟩
  intro x hx
  have hm : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y : V ↦ G y) := by
    rw [show (fun y : V ↦ G y) = g.val from funext h]
    exact g.contMDiff
  exact (contMDiffAt_subtype_iff (f := G) (x := (⟨x,hx⟩ : V))).mp (hm _)

theorem potential_of_imaginary {s : Split z} {t : Split w}
    {θ φ : M → E → ℝ} (hs : Represents s θ) (ht : Represents t φ)
    (h : HasImaginaryPrimitiveCombination z w) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ HasPotential E (a • θ + b • φ) := by
  obtain ⟨a,b,hab,V,hV,j,hle,g,hg⟩ := h
  choose G hG he using (fun i ↦ local_extension (V i) (g i))
  let L (i : M) := a • s.f (j i) + b • t.f (j i)
  let F (i : M) := L i - G i
  have hd (i x : M) (hx : x ∈ V i) : ContMDiffAt J C ∞ (F i) x :=
    (s.smooth_linear t a b (hle i hx)).sub (contMDiffAt_real (hG i x hx))
  have hmatch (i k x : M) (hi : x ∈ V i) (hk : x ∈ V k) : (F i x).im = (F k x).im := by
    let W : Opens M := V i ⊓ V k
    let v : W := ⟨x,hi,hk⟩
    have hu : W ≤ V i := inf_le_left
    have hv : W ≤ V k := inf_le_right
    have hh := hg W i k hu hv v
    unfold holomorphicEdge at hh
    rw [← value_eq z (j i) (j k) (hu.trans (hle i)) (hv.trans (hle k)) v,
      ← value_eq w (j i) (j k) (hu.trans (hle i)) (hv.trans (hle k)) v,
      ← s.sub_linear t a b (hle i (hu v.property)) (hle k (hv v.property)),
      ← he k,← he i] at hh
    change (L k x - L i x).im = (G k x - G i x).im at hh
    simp only [F,Pi.sub_apply,Complex.sub_im] at hh ⊢
    linarith
  obtain ⟨u,hu,hp⟩ := glue_imaginary hV F hd hmatch
  refine ⟨a,b,hab,u,hu,?_⟩
  intro x
  obtain ⟨i,hx⟩ : ∃ i, x ∈ V i := Opens.mem_iSup.mp (by rw [hV]; trivial)
  refine ⟨Complex.re ∘ F i,?_⟩
  filter_upwards [(V i).isOpen.eventually_mem hx] with y hy
  have hr : ContMDiffAt J 𝓘(ℝ) ∞ (Complex.re ∘ F i) y := Complex.reCLM.contMDiff.contMDiffAt.comp y (hd i y hy)
  refine ⟨hr,?_⟩
  intro v
  have heq : F i =ᶠ[𝓝 y] pair (Complex.re ∘ F i) u := by
    filter_upwards [(V i).isOpen.eventually_mem hy] with p h
    exact hp i p h
  have hdef : defect E (F i) y = defect E (pair (Complex.re ∘ F i) u) y := by
    funext m
    unfold defect
    rw [heq.mfderiv_eq]
    rfl
  refine Eq.trans ?_ (defect_pair hr (hu y) v)
  rw [← hdef]
  have hiy := hle i hy
  have h₁ : defect E (F i) y = a • θ y + b • φ y := by
    unfold F L
    rw [defect_sub (s.smooth_linear t a b hiy) (contMDiffAt_real (hG i y hy)),
      defect_zero (hG i y hy),sub_zero,defect_linear a b (s.smooth _ _ hiy) (t.smooth _ _ hiy),
      hs _ _ hiy,ht _ _ hiy]
  rw [h₁]
  rfl

end Potentials
end ComplexGeometry.SurfaceAnalysis

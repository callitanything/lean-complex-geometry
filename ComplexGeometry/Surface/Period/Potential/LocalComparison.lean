module

public import ComplexGeometry.Surface.Period.Potential.SquaredNorm
public import ComplexGeometry.Surface.Period.Potential.LocalPotential
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
import ComplexGeometry.Surface.Period.Potential.Gluing

/-!
# Comparing imaginary differences from squared norms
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

theorem localPotential_of_imaginary {s : ImSplit z} {t : ImSplit w}
    (h : HasImaginaryPrimitiveCombination z w) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ LocalPotential s t a b := by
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
  refine ⟨j i,hle i hx,Complex.re ∘ F i,?_⟩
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
  have h₁ : defect E (F i) y = a • defect E (s.f (j i)) y + b • defect E (t.f (j i)) y := by
    unfold F L
    rw [defect_sub (s.smooth_linear t a b hiy) (contMDiffAt_real (hG i y hy)),
      defect_zero (hG i y hy),sub_zero,defect_linear a b (s.smooth _ _ hiy) (t.smooth _ _ hiy)]
  rw [h₁]

theorem localPotential_iff [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E]
    (s : ImSplit z) (t : ImSplit w) :
    HasImaginaryPrimitiveCombination z w ↔
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ LocalPotential s t a b := by
  refine ⟨localPotential_of_imaginary,?_⟩
  rintro ⟨a,b,hab,h⟩
  exact imaginary_of_localPotential hab h

theorem compare_square [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ M] (hU : iSup U = ⊤)
    (hs : HasSquareImaginaryDifference z)
    (hw : d (holomorphicAdditiveSheaf E M) U 1 w = 0) :
    ∃ (S : SquareData E U) (s : ImSplit z) (t : Split w),
      s.f = (fun i ↦ pair 0 (sqHalf (S.G i))) ∧
      (HasImaginaryPrimitiveCombination z w ↔
        ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ LocalPotential s t.toIm a b) := by
  obtain ⟨S,hS⟩ := square_data hs
  obtain ⟨t⟩ := exists_split hU hw
  let s := ImSplit.ofFunction z (fun i ↦ sqHalf (S.G i))
    (fun i x hi ↦ smooth_sqHalf (contMDiffAt_real (S.holo i x hi))) hS
  exact ⟨S,s,t,rfl,localPotential_iff s t.toIm⟩

end Potentials
end ComplexGeometry.SurfaceAnalysis

module

public import ComplexGeometry.Sheaf.Comparison.Real.ImaginaryPrimitive
public import ComplexGeometry.Surface.Period.Potential.Linearity
public import ComplexGeometry.Surface.Period.Potential.Splitting

/-!
# Imaginary parts of local potentials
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

structure ImSplit (z : A (holomorphicAdditiveSheaf E M) U 1) where
  f : M → M → ℂ
  smooth : ∀ i x, x ∈ U i → ContMDiffAt J C ∞ (f i) x
  sub : ∀ i j x, x ∈ U i → x ∈ U j → (f j x - f i x).im = (value z i j x).im

def Split.toIm (s : Split z) : ImSplit z where
  f := s.f
  smooth := s.smooth
  sub := by intro i j x hi hj; rw [s.sub i j x hi hj]

def ImSplit.ofFunction (z : A (holomorphicAdditiveSheaf E M) U 1) (s : M → M → ℝ)
    (hs : ∀ i x, x ∈ U i → ContMDiffAt J 𝓘(ℝ) ∞ (s i) x)
    (hz : ∀ i j x, x ∈ U i → x ∈ U j → s j x - s i x = (value z i j x).im) : ImSplit z where
  f := fun i ↦ pair 0 (s i)
  smooth := fun i x hx ↦ smooth_pair contMDiffAt_const (hs i x hx)
  sub := fun i j x hi hj ↦ (Complex.sub_im _ _).trans (hz i j x hi hj)

def LocalPotential (s : ImSplit z) (t : ImSplit w) (a b : ℝ) : Prop :=
  ∃ u : M → ℝ, ContMDiff J 𝓘(ℝ) ∞ u ∧
    ∀ x : M, ∃ i : M, x ∈ U i ∧ ∃ r : M → ℝ, ∀ᶠ y in 𝓝 x,
      ContMDiffAt J 𝓘(ℝ) ∞ r y ∧
        ∀ v : E, (a • defect E (s.f i) y + b • defect E (t.f i) y) v =
          derivReal E u y (Complex.I • v) - derivReal E r y v

theorem ImSplit.smooth_linear (s : ImSplit z) (t : ImSplit w) (a b : ℝ) {i x : M} (hx : x ∈ U i) :
    ContMDiffAt J C ∞ (a • s.f i + b • t.f i) x := by
  exact ((a • ContinuousLinearMap.id ℝ ℂ).contMDiff.contMDiffAt.comp x
    (s.smooth i x hx)).add ((b • ContinuousLinearMap.id ℝ ℂ).contMDiff.contMDiffAt.comp x
    (t.smooth i x hx))

theorem ImSplit.sub_linear (s : ImSplit z) (t : ImSplit w) (a b : ℝ) {i j x : M}
    (hi : x ∈ U i) (hj : x ∈ U j) :
    ((a • s.f j + b • t.f j) x - (a • s.f i + b • t.f i) x).im =
      ((a : ℂ) * value z i j x + (b : ℂ) * value w i j x).im := by
  have hs := s.sub i j x hi hj
  have ht := t.sub i j x hi hj
  simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul,Complex.add_im,
    Complex.sub_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero] at hs ht ⊢
  rw [← hs,← ht]
  ring

theorem imaginary_of_localPotential [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E]
    {s : ImSplit z} {t : ImSplit w} {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (h : LocalPotential s t a b) : HasImaginaryPrimitiveCombination z w := by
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
  refine ⟨a,b,hab,V,hc,j,hle,g,?_⟩
  intro W i k hi hk v
  unfold holomorphicEdge
  rw [← value_eq z (j i) (j k) (hi.trans (hle i)) (hk.trans (hle k)) v,
    ← value_eq w (j i) (j k) (hi.trans (hle i)) (hk.trans (hle k)) v,
    ← s.sub_linear t a b (hle i (hi v.property)) (hle k (hk v.property))]
  change _ = (F k v - F i v).im
  have hpair (n : M) : (pair (r n) u v).im = u v := rfl
  simp only [F,Pi.sub_apply,Complex.sub_im,hpair]
  ring

end Potentials
end ComplexGeometry.SurfaceAnalysis

module

public import ComplexGeometry.Surface.Period.Potential.Linearity
public import ComplexGeometry.Sheaf.Comparison.Real.ImaginaryPrimitive
public import ComplexGeometry.Surface.Period.Potential.Splitting

/-!
# Lifting a linear combination of imaginary parts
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

variable {U : M → Opens M}
  {z w : A (holomorphicAdditiveSheaf E M) U 1}

def HasPotential (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] (θ : M → E → ℝ) : Prop :=
  ∃ u : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ u ∧
    ∀ x : M, ∃ r : M → ℝ, ∀ᶠ y in 𝓝 x,
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ r y ∧
        ∀ v : E, θ y v = derivReal E u y (Complex.I • v) - derivReal E r y v

def Represents (s : Split z) (θ : M → E → ℝ) : Prop :=
  ∀ i x, x ∈ U i → θ x = defect E (s.f i) x

theorem Split.smooth_linear (s : Split z) (t : Split w) (a b : ℝ) {i x : M} (hx : x ∈ U i) :
    ContMDiffAt J C ∞ (a • s.f i + b • t.f i) x := by
  have h₁ : ContMDiffAt J C ∞ (a • s.f i) x :=
    (a • ContinuousLinearMap.id ℝ ℂ).contMDiff.contMDiffAt.comp x (s.smooth i x hx)
  have h₂ : ContMDiffAt J C ∞ (b • t.f i) x :=
    (b • ContinuousLinearMap.id ℝ ℂ).contMDiff.contMDiffAt.comp x (t.smooth i x hx)
  exact h₁.add h₂

theorem Split.sub_linear (s : Split z) (t : Split w) (a b : ℝ) {i j x : M}
    (hi : x ∈ U i) (hj : x ∈ U j) :
    (a • s.f j + b • t.f j) x - (a • s.f i + b • t.f i) x =
      (a : ℂ) * value z i j x + (b : ℂ) * value w i j x := by
  rw [← s.sub i j x hi hj,← t.sub i j x hi hj]
  simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul]
  ring

theorem imaginary_of_potential [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E] (hU : iSup U = ⊤) {s : Split z} {t : Split w}
    {θ φ : M → E → ℝ} (hs : Represents s θ) (ht : Represents t φ)
    {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (h : HasPotential E (a • θ + b • φ)) :
    HasImaginaryPrimitiveCombination z w := by
  obtain ⟨u,hu,hx⟩ := h
  have hh (x : M) : ∃ i, x ∈ U i := Opens.mem_iSup.mp (by rw [hU]; trivial)
  choose j hj using hh
  choose r hr using hx
  have hp (x : M) : ∃ W : Opens M, x ∈ W ∧ W ≤ U (j x) ∧
      ∀ y ∈ W, ContMDiffAt J 𝓘(ℝ) ∞ (r x) y ∧
        ∀ v : E, (a • θ + b • φ) y v = derivReal E u y (Complex.I • v) - derivReal E (r x) y v := by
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
    rw [defect_sub hd hp,defect_linear a b (s.smooth _ _ hi) (t.smooth _ _ hi),sub_eq_zero,
      ← hs (j i) y hi, ← ht (j i) y hi]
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

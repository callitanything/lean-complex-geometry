module

public import ComplexGeometry.LineBundle.Pullback.Basic
public import ComplexGeometry.LineBundle.Section.Operations
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Locally extendible values of a line bundle along a subset
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {Z : Set X}
  {ι : Type*} {L : LineCocycle E X ι}

variable (L) in
/-- A section on the underlying set, given by holomorphic extensions of
its local coefficients. No data in nilpotent directions are prescribed. -/
def IsSectionAlong (Z : Set X) (w : X → ℂ) : Prop :=
  ∀ x ∈ Z, ∃ f : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x ∧
    ∀ᶠ y in 𝓝 x, y ∈ Z → L.coeff w (L.indexAt x) y = f y

variable {w : X → ℂ}

theorem isSectionAlong_val (w : L.sections) (Z : Set X) : L.IsSectionAlong Z w.val := by
  intro x _
  exact ⟨_,L.mem_sections_iff_at_index.mp w.property x,Eventually.of_forall fun _ _ ↦ rfl⟩

theorem IsSectionAlong.mono (h : L.IsSectionAlong Z w) {W : Set X} (hw : W ⊆ Z) :
    L.IsSectionAlong W w := by
  intro x hx
  obtain ⟨g,hg,he⟩ := h x (hw hx)
  exact ⟨g,hg,he.mono fun _ ha hz ↦ ha (hw hz)⟩

theorem IsSectionAlong.pullback (h : L.IsSectionAlong Z w)
    {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace Y] [ChartedSpace F Y] {p : Y → X}
    (hp : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ p) :
    (L.pullback hp).IsSectionAlong (p ⁻¹' Z) (w ∘ p) := by
  intro x hx
  obtain ⟨g,hg,he⟩ := h (p x) hx
  exact ⟨g ∘ p,hg.comp x (hp x),(hp x).continuousAt.eventually he⟩

theorem IsSectionAlong.pow (h : L.IsSectionAlong Z w) (k : ℕ) :
    (L.power k).IsSectionAlong Z (fun x ↦ w x ^ k) := by
  intro x hx
  obtain ⟨f,hf,he⟩ := h x hx
  refine ⟨fun y ↦ f y ^ k,hf.pow k,?_⟩
  filter_upwards [he] with y hy hz
  rw [← hy hz,coeff,coeff,mul_pow]
  rfl

theorem IsSectionAlong.local_div {u : L.sections} (h : L.IsSectionAlong Z w)
    (hn : ∀ x ∈ Z, u.val x ≠ 0) :
    ∀ x ∈ Z, ∃ f : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x ∧
      ∀ᶠ y in 𝓝 x, y ∈ Z → w y / u.val y = f y := by
  intro x hx
  obtain ⟨g,hg,he⟩ := h x hx
  have hu := L.mem_sections_iff_at_index.mp u.property x
  have hu' := mt (L.coeff_eq_zero_iff u.val (L.mem_domain x)).mp (hn x hx)
  refine ⟨_,hg.div₀ hu hu',?_⟩
  filter_upwards [he,(L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)] with y hy hd hz
  rw [Pi.div_apply,← hy hz]
  exact (mul_div_mul_left _ _ (L.factor_ne_zero (L.mem_domain y) hd)).symm

theorem IsSectionAlong.inv (h : L.IsSectionAlong Z w) (hn : ∀ x ∈ Z, w x ≠ 0) :
    (L.power (-1)).IsSectionAlong Z (fun x ↦ (w x)⁻¹) := by
  intro x hx
  obtain ⟨f,hf,he⟩ := h x hx
  have hne : f x ≠ 0 :=
    (he.self_of_nhds hx).symm.trans_ne
      (mt (L.coeff_eq_zero_iff w (L.mem_domain x)).mp (hn x hx))
  refine ⟨_,hf.inv₀ hne,?_⟩
  filter_upwards [he] with y hy hz
  rw [← hy hz,coeff,coeff]
  change L.factor (L.indexAt y) (L.indexAt x) y ^ (-1 : ℤ) * _ = _
  rw [zpow_neg_one, mul_inv]

end LineCocycle

end ComplexGeometry

module

import ComplexGeometry.Topology.Covering.Homology.CoveringRetraction
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Restricting a local product to a smaller tube

Only continuity and compatibility with the projection are needed for
this step, including the connectedness conclusion for covers.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace

namespace ComplexGeometry

variable {M B T : Type*} [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace T]
  {p : M → B} (hp : Continuous p)

/-- The open tube over a given open in the base. -/
abbrev fiberTube (U : Opens B) : Opens M := Opens.comap ⟨p, hp⟩ U

/-- The restricted projection with codomain the given open. -/
def tubeProjection (U : Opens B) (x : fiberTube hp U) : U := ⟨p x.val, x.property⟩

@[simp]
theorem tubeProjection_val (U : Opens B) (x : fiberTube hp U) :
    (tubeProjection hp U x).val = p x.val := by
  rfl

theorem continuous_tubeProjection (U : Opens B) : Continuous (tubeProjection hp U) := by
  exact (hp.comp continuous_subtypeVal).subtype_mk _

variable {U V : Opens B}

theorem exists_tubeProduct_of_le (h : U ≤ V)
    (e : fiberTube hp V ≃ₜ V × T) (he : ∀ x, (e x).1 = tubeProjection hp V x) :
    ∃ g : fiberTube hp U ≃ₜ U × T, ∀ x, (g x).1 = tubeProjection hp U x := by
  let inc : fiberTube hp U → fiberTube hp V := fun x ↦ ⟨x.val, h x.property⟩
  have hinc : Continuous inc := continuous_subtypeVal.subtype_mk _
  let f : fiberTube hp U → U × T := fun x ↦
    (⟨(e (inc x)).1.val, by
      have heq := congrArg Subtype.val (he (inc x))
      change (e (inc x)).1.val = p x.val at heq
      rw [heq]
      exact x.property⟩, (e (inc x)).2)
  let g : U × T → fiberTube hp U := fun z ↦
    ⟨(e.symm (⟨z.1.val, h z.1.property⟩, z.2)).val, by
      have hz := he (e.symm (⟨z.1.val, h z.1.property⟩, z.2))
      have hz' := congrArg Subtype.val hz
      simp only [Homeomorph.apply_symm_apply] at hz'
      change z.1.val = p (e.symm (⟨z.1.val, h z.1.property⟩, z.2)).val at hz'
      change p (e.symm (⟨z.1.val, h z.1.property⟩, z.2)).val ∈ U
      rw [← hz']
      exact z.1.property⟩
  have hf : Continuous f := by
    apply Continuous.prodMk
    · exact ((e.continuous.comp hinc).fst.subtypeVal).subtype_mk _
    · exact (e.continuous.comp hinc).snd
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    apply continuous_subtypeVal.comp
    apply e.symm.continuous.comp
    exact ((continuous_fst.subtypeVal).subtype_mk _).prodMk continuous_snd
  refine ⟨⟨⟨f, g, ?_, ?_⟩, hf, hg⟩, ?_⟩
  · intro x
    apply Subtype.ext
    simp [f, g, inc]
  · intro z
    have hi : inc (g z) = e.symm (⟨z.1.val, h z.1.property⟩, z.2) := Subtype.ext rfl
    apply Prod.ext
    · apply Subtype.ext
      change (e (inc (g z))).1.val = z.1.val
      rw [hi, e.apply_symm_apply]
    · change (e (inc (g z))).2 = z.2
      rw [hi, e.apply_symm_apply]
  · intro x
    apply Subtype.ext
    change (e (inc x)).1.val = p x.val
    exact congrArg Subtype.val (he (inc x))

variable {D : Type*} [TopologicalSpace D] [AddCommGroup D] [Module ℝ D]
  [ContinuousAdd D] [ContinuousSMul ℝ D] {W : Opens D}

theorem isConnected_fiber_of_tube_cover {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y]
    {q : Y → fiberTube hp U} (hq : IsCoveringMap q)
    (e : fiberTube hp U ≃ₜ U × T) (he : ∀ x, (e x).1 = tubeProjection hp U x)
    (χ : U ≃ₜ W) (hw : Convex ℝ (W : Set D)) (c : U) :
    IsConnected ((tubeProjection hp U ∘ q) ⁻¹' {c}) := by
  let ee : fiberTube hp U ≃ₜ T × W := e.trans ((Homeomorph.prodCongr χ (Homeomorph.refl T)).trans (Homeomorph.prodComm W T))
  have hh : ∀ x, (ee x).2 = χ (tubeProjection hp U x) := by
    intro x
    simp [ee, he x]
  have ht := isConnected_fiber_of_covering_of_product hq hw ee hh (χ c)
  convert ht using 1
  ext x
  simp only [mem_preimage, mem_singleton_iff, Function.comp_apply]
  exact χ.injective.eq_iff.symm

end ComplexGeometry

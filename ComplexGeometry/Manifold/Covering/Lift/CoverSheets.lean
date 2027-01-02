module

public import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
public import Mathlib.Topology.Covering.Basic
import ComplexGeometry.Manifold.Covering.FiniteCover

/-!
# Local inverse branches for a holomorphic covering of given degree
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

theorem hasLocalSheets_of_card_fiber {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]
    {p : X → Y} (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p)
    (hc : IsCoveringMap p) {d : ℕ} (hd : 0 < d)
    (hcard : ∀ y, Nat.card {x : X // p x = y} = d) : HasLocalSheets E p d := by
  classical
  intro y
  let fiber (y : Y) := ↥(p ⁻¹' {y})
  let ecard : fiber y ≃ {x : X // p x = y} :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun x ↦ ⟨x.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard' : Nat.card (fiber y) = d := (Nat.card_congr ecard).trans (hcard y)
  have hpos : 0 < Nat.card (fiber y) := hcard' ▸ hd
  let : Nonempty (fiber y) := Nat.card_pos_iff.mp hpos |>.1
  let : Finite (fiber y) := Nat.card_pos_iff.mp hpos |>.2
  let a : Fin d ≃ fiber y := (Finite.equivFinOfCardEq hcard').symm
  let e := (hc y).toTrivialization
  have hy : y ∈ e.baseSet := (hc y).mem_toTrivialization_baseSet
  let branch (i : Fin d) (z : Y) : X := e.toOpenPartialHomeomorph.symm (z, a i)
  let b (i : Fin d) : X := branch i y
  let σ (i : Fin d) : Y → X := (hp (b i)).localInverse
  have hb (i : Fin d) : p (b i) = y := e.proj_symm_apply' hy
  have hnear (i : Fin d) : ∀ᶠ z in 𝓝 y,
      z ∈ (hp (b i)).localInverse.source ∧
      branch i z ∈ (hp (b i)).localInverse.target ∧ z ∈ e.baseSet := by
    have hs' : (hp (b i)).localInverse.source ∈ 𝓝 y := by
      rw [← hb i]
      exact (hp (b i)).localInverse_open_source.mem_nhds
        (hp (b i)).localInverse_mem_source
    have ht : (hp (b i)).localInverse.target ∈ 𝓝 (b i) :=
      (hp (b i)).localInverse.open_target.mem_nhds
        (hp (b i)).localInverse_mem_target
    have hbt : Filter.Tendsto (branch i) (𝓝 y) (𝓝 (b i)) :=
      (e.continuousAt_symm_prodMk_left hy).tendsto
    filter_upwards [hs', hbt ht, e.open_baseSet.mem_nhds hy] with z hz₁ hz₂ hz₃
    exact ⟨hz₁, hz₂, hz₃⟩
  have hall : ∀ᶠ z in 𝓝 y, ∀ i, z ∈ (hp (b i)).localInverse.source ∧
      branch i z ∈ (hp (b i)).localInverse.target ∧ z ∈ e.baseSet :=
    Filter.eventually_all.mpr hnear
  obtain ⟨U, hUsub, hUopen, hyU⟩ := mem_nhds_iff.mp hall
  refine ⟨U, σ, hUopen, hyU, ?_, ?_⟩
  · intro i z
    exact (hp (b i)).localInverse.isLocalDiffeomorphAt _ _ _ (hUsub z.2 i).1
  · intro z hz
    have hbr (i : Fin d) : branch i z = σ i z := by
      have hi := hUsub hz i
      have hproj : p (branch i z) = z := e.proj_symm_apply' hi.2.2
      have hleft := (hp (b i)).localInverse_left_inv hi.2.1
      simpa [hproj, σ] using hleft.symm
    have hzbase : z ∈ e.baseSet := (hUsub hz (⟨0, hd⟩ : Fin d)).2.2
    let q : Fin d ≃ {x : X // p x = z} := a.trans (e.preimageSingletonHomeomorph hzbase).toEquiv.symm
    refine ⟨q, ?_⟩
    intro i
    change ((e.preimageSingletonHomeomorph hzbase).symm (a i)).val = σ i z
    simpa only [Bundle.Trivialization.preimageSingletonHomeomorph_symm_apply] using hbr i

end ComplexGeometry

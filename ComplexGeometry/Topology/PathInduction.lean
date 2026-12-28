module

public import Mathlib.Topology.Subpath

/-!
# Checking a property of paths by passing to small neighbourhoods

The property may depend on both endpoints. A local statement stable
under composition and homotopy relative to the endpoints extends to
all paths.
-/

public section

open Function Set
open scoped Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B]

private theorem path_property_cast (R : ∀ a b : B, Path a b → Prop)
    {a b c d : B} (p : Path a b) (h₁ : c = a) (h₂ : d = b) (h : R a b p) :
    R c d (p.cast h₁ h₂) := by
  subst c
  subst d
  exact h

/-- It suffices to check the property on paths in one neighbourhood of each point. -/
theorem path_induction_of_local (R : ∀ a b : B, Path a b → Prop)
    (hlocal : ∀ x : B, ∃ U ∈ 𝓝 x, ∀ (a b : B) (γ : Path a b), range γ ⊆ U → R a b γ)
    (htrans : ∀ {a b c : B} (γ : Path a b) (δ : Path b c),
      R a b γ → R b c δ → R a c (γ.trans δ))
    (hhom : ∀ {a b : B} {γ δ : Path a b}, γ.Homotopic δ → R a b γ → R a b δ)
    {a b : B} (γ : Path a b) : R a b γ := by
  let P (t : unitInterval) : Prop := R (γ 0) (γ t) (γ.subpath 0 t)
  have hmove (s t : unitInterval) (U : Set B)
      (hu : ∀ (a b : B) (p : Path a b), range p ⊆ U → R a b p)
      (hseg : range (γ.subpath s t) ⊆ U) : P s → P t := by
    intro h
    have ht := hu _ _ (γ.subpath s t) hseg
    exact hhom (Path.Homotopic.subpath_trans_subpath γ 0 s t) (htrans _ _ h ht)
  have hnear (t : unitInterval) : ∀ᶠ s in 𝓝 t, P t ↔ P s := by
    obtain ⟨U, hU, hu⟩ := hlocal (γ t)
    have hn : γ ⁻¹' U ∈ 𝓝 t := γ.continuous.continuousAt.preimage_mem_nhds hU
    obtain ⟨l, u, htI, hI, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hn
    filter_upwards [hI] with s hs
    have hseg : range (γ.subpath t s) ⊆ U := by
      rw [Path.range_subpath]
      exact image_subset_iff.mpr ((uIcc_subset_Icc htI hs).trans hsub)
    have hseg' : range (γ.subpath s t) ⊆ U := by
      rw [Path.range_subpath, uIcc_comm]
      exact image_subset_iff.mpr ((uIcc_subset_Icc htI hs).trans hsub)
    exact ⟨hmove t s U hu hseg, hmove s t U hu hseg'⟩
  have hPo : IsOpen {t | P t} := isOpen_iff_mem_nhds.mpr fun t ht ↦
    (hnear t).mono fun s hts ↦ hts.mp ht
  have hPc : IsClosed {t | P t} := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    filter_upwards [hnear t] with s hts hs
    exact ht (hts.mpr hs)
  have hP0 : P 0 := by
    obtain ⟨U, hU, hu⟩ := hlocal (γ 0)
    apply hu
    rw [Path.range_subpath]
    simpa using mem_of_mem_nhds hU
  have hPall : {t | P t} = univ := (show IsClopen {t | P t} from ⟨hPc, hPo⟩).eq_univ ⟨0, hP0⟩
  have hP1 : P 1 := by
    have : (1 : unitInterval) ∈ {t | P t} := hPall ▸ mem_univ 1
    exact this
  have hc := path_property_cast R (γ.subpath 0 1) γ.source.symm γ.target.symm hP1
  have he : (γ.subpath 0 1).cast γ.source.symm γ.target.symm = γ := by
    ext t
    simp [Path.subpath_zero_one]
  rwa [he] at hc

end ComplexGeometry

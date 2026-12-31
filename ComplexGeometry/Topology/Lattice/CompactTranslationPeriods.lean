module

public import ComplexGeometry.Topology.Lattice.TranslationPeriods
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Translation periods span the model over a compact quotient
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace Y] [CompactSpace Y] {π : E → Y}

/-- If the fibers of the quotient are cosets of the period group, a
linear functional vanishing on that group descends to the compact target. -/
theorem span_translationPeriods_eq_top (hπ : Topology.IsQuotientMap π)
    (he : ∀ x y, π x = π y → x - y ∈ translationPeriods π) :
    Submodule.span ℝ (translationPeriods π : Set E) = ⊤ := by
  by_contra hs
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hs)
  let g : Y → ℝ := f ∘ surjInv hπ.surjective
  have hgf : g ∘ π = f := by
    funext x
    have hm := he _ _ (surjInv_eq hπ.surjective (π x))
    have hz := LinearMap.mem_ker.mp (hker (Submodule.subset_span hm))
    exact sub_eq_zero.mp ((map_sub f _ _).symm.trans hz)
  have hg : Continuous g := hπ.continuous_iff.mpr (hgf.symm ▸ f.continuous_of_finiteDimensional)
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn
    ⟨π 0,mem_univ _⟩ hg.continuousOn
  obtain ⟨u,rfl⟩ := hπ.surjective y
  have hn (v : E) : f v ≤ 0 := by
    have hle : g (π (u + v)) ≤ g (π u) := hy (mem_univ _)
    change (g ∘ π) _ ≤ (g ∘ π) _ at hle
    rwa [hgf,map_add,add_le_iff_nonpos_right] at hle
  apply hf
  ext v
  exact le_antisymm (hn v) (by simpa using hn (-v))

theorem isZLattice_translationPeriods_of_compact (hπ : IsLocalHomeomorph π)
    (hs : Surjective π) (he : ∀ x y, π x = π y → x - y ∈ translationPeriods π)
    [DiscreteTopology (translationPeriods π)] : IsZLattice ℝ (translationPeriods π) :=
  ⟨span_translationPeriods_eq_top (hπ.isOpenMap.isQuotientMap hπ.continuous hs) he⟩

end ComplexGeometry

module

public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Manifold.Canonical.Cover.Monodromy
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import ComplexGeometry.Topology.Map.LocalHomeomorphism.FiniteFibers
import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import ComplexGeometry.Manifold.Canonical.Cover.Components
import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
import ComplexGeometry.Manifold.Covering.FiniteCover
import ComplexGeometry.Topology.Covering.Components.FundamentalIndex
import ComplexGeometry.Torus.Basic

/-!
# Fundamental groups of tori and their unramified quotients

A torus has a free abelian fundamental group of twice its complex
dimension. In dimension two the kernel of the monodromy of the connected
canonical cover of a surface covered by a torus is free abelian of rank four.
-/

public section

open Function Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

local instance torusFundamentalProperSpace : ProperSpace E := FiniteDimensional.proper ℂ E

theorem equiv_integral_coordinates (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    Nonempty (Multiplicative L ≃* Multiplicative (Fin (2 * finrank ℂ E) → ℤ)) := by
  have := FiniteDimensional.trans ℝ ℂ E
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  have hl : finrank ℤ L = 2 * finrank ℂ E := by
    rw [ZLattice.rank ℝ L, ← finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
  exact ⟨AddEquiv.toMultiplicative (finBasisOfFinrankEq ℤ L hl).equivFun.toAddEquiv⟩

theorem IsComplexTorus.fundamentalGroup (h : IsComplexTorus E Y) (y : Y) :
    Nonempty (FundamentalGroup Y y ≃* Multiplicative (Fin (2 * finrank ℂ E) → ℤ)) := by
  obtain ⟨L, _, _, ⟨e⟩⟩ := h
  have hp := (isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd
    (G := L) (E := E)).homeomorph_comp e.toHomeomorph
  obtain ⟨x, hx⟩ := hp.surjective y
  let g := (hp.fundamentalGroupEquiv (x := y) ⟨x, hx⟩).trans
    (MulEquiv.inv' (Multiplicative L)).symm
  obtain ⟨a⟩ := equiv_integral_coordinates L
  exact ⟨g.trans a⟩

variable [T2Space Y]

theorem HasTorusCover.exists_finiteIndex_lattice (h : HasTorusCover E Y) (y : Y) :
    ∃ H : Subgroup (FundamentalGroup Y y), H.FiniteIndex ∧
      Nonempty (H ≃* Multiplicative (Fin (2 * finrank ℂ E) → ℤ)) := by
  have := h.connectedSpace
  obtain ⟨L, _, _, π, hπ, hs⟩ := h
  have := compactSpace_complexTorus L
  obtain ⟨x, hx⟩ := hs y
  obtain ⟨d, hd, hloc⟩ := exists_finite_local_sheets hπ
  have h' : HasLocalSheets E π d := hloc
  have hc := isCoveringMap_of_constant_card hπ.isLocalHomeomorph hd h'.card_fiber
  have hf := Nat.finite_of_card_ne_zero ((h'.card_fiber y).trans_ne hd.ne')
  obtain ⟨H, hi, ⟨e⟩⟩ := exists_finiteIndex_subgroup_of_covering hc hx hf
  obtain ⟨g⟩ := (isComplexTorus_translationQuotient L).fundamentalGroup x
  exact ⟨H, hi, ⟨e.trans g⟩⟩

variable [IsManifold 𝓘(ℂ, E) ∞ Y]

/-- The monodromy has a kernel of rank four and index the canonical order.
In particular the lattice subgroup here is normal. -/
theorem HasTorusCover.exists_lattice_kernel (h : HasTorusCover E Y) (hE : finrank ℂ E = 2)
    (y : Y) :
    ∃ χ : FundamentalGroup Y y →* rootsOfUnity (canonicalOrder E Y) ℂ,
      Surjective χ ∧ χ.ker.index = canonicalOrder E Y ∧
        Nonempty (χ.ker ≃* Multiplicative (Fin 4 → ℤ)) := by
  have := h.compactSpace
  have := h.connectedSpace
  obtain ⟨f, hf, h₀⟩ := mem_trivialDegrees_iff.mp
    ((mem_trivialDegrees_iff_order_dvd E Y (canonicalOrder E Y)).mpr (dvd_refl _))
  let s : canonicalPower E Y (canonicalOrder E Y) := ⟨f, hf⟩
  let R := CanonicalRoot s h.canonicalOrder_pos h₀
  let : ConnectedSpace R := CanonicalRoot.connectedSpace_of_order rfl
  have hr : IsComplexTorus E R := h.canonicalRoot_isComplexTorus hE rfl
  obtain ⟨x, χ, _, hχ, hi, ⟨e⟩⟩ := CanonicalRoot.exists_monodromy
    (s := s) (hn := h.canonicalOrder_pos) (hs := h₀) y
  have hf := hr.fundamentalGroup x
  rw [hE] at hf
  exact ⟨χ, hχ, hi, ⟨e.trans hf.some⟩⟩

end ComplexGeometry

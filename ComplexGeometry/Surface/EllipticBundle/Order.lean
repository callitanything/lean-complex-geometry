module

public import ComplexGeometry.Surface.EllipticBundle.Adapted
import ComplexGeometry.Surface.EllipticBundle.Betti
import ComplexGeometry.Manifold.Canonical.Descent.CoverVolume
import ComplexGeometry.Analysis.Jacobian.ConjugateJacobian
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.EllipticBundle.Character
import ComplexGeometry.Surface.EllipticBundle.Group
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The canonical character of an elliptic bundle over an elliptic curve

A change of origin in the fibers has no effect on the Jacobian. The
canonical order of the total space is exactly the order of the linear
action on the fiber lattice.
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [T2Space Y]
  {B F : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology F]
  {f : Y → EllipticQuotient B} [IsZLattice ℝ F]

namespace EllipticCoordinates

theorem jacobian_shear [FiniteDimensional ℂ E] (j : E ≃L[ℂ] ℂ × ℂ)
    {g : ℂ × ℂ → ℂ × ℂ} {a b c : ℂ}
    (hf : ∀ x, (g x).1 = a * x.1 + b)
    (hg : ∀ x, (g x).2 = c * x.2 + (g (x.1, 0)).2)
    (u v : ℂ → ℂ) (z : E)
    (hd : DifferentiableAt ℂ (shear j v ∘ g ∘ (shear j u).symm) z) :
    jacobian (shear j v ∘ g ∘ (shear j u).symm) z = a * c := by
  refine jacobian_triangular_coordinates j hd (b := b)
    (g := fun w ↦ (g (w, 0)).2 - c * u w + v (a * w + b)) ?_
  intro w
  simp only [comp_apply, shear, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    ContinuousLinearEquiv.apply_symm_apply, hf]
  rw [hg]
  congr 1
  ring

variable [IsManifold 𝓘(ℂ, E) ∞ Y] [CompactSpace Y] [ConnectedSpace Y]
  (t : EllipticCoordinates E B F f)

theorem canonicalOrder_eq (hE : finrank ℂ E = 2) :
    canonicalOrder E Y = orderOf t.linearCharacter := by
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [hE]; decide)
  obtain ⟨e⟩ : Nonempty (E ≃ₗ[ℂ] ℂ × ℂ) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp [finrank_prod, hE])
  let j := e.toContinuousLinearEquiv
  apply canonicalOrder_eq_of_cover_coordinates t.quotient t.linearCharacter
    (shear j) (t.exists_shear j)
  intro g u v z hd
  have hf (x : ℂ × ℂ) : (g • x).1 = 1 * x.1 + (t.displacement g).toAdd.val := by
    rw [t.fst_smul, one_mul, add_comm]
  rw [t.linearCharacter_apply, ← one_mul (t.slope g 0)]
  exact jacobian_shear j (g := fun x ↦ g • x) hf (t.snd_smul g) u v z hd

end EllipticCoordinates

variable [IsManifold 𝓘(ℂ, E) ∞ Y]

namespace HasEllipticBundle

variable [CompactSpace Y] [ConnectedSpace Y] (h : HasEllipticBundle E Y) (hE : finrank ℂ E = 2)

include h hE

theorem canonicalOrder_cases :
    canonicalOrder E Y = 1 ∨ canonicalOrder E Y = 2 ∨ canonicalOrder E Y = 3 ∨
    canonicalOrder E Y = 4 ∨ canonicalOrder E Y = 6 := by
  obtain ⟨B, F, _, _, _, _, f, hf⟩ := h
  obtain ⟨t⟩ := hf.nonempty_ellipticCoordinates
  rw [t.canonicalOrder_eq hE]
  exact t.linearCharacter_order

theorem firstBettiNumber_eq_two_iff_order :
    firstBettiNumber Y = 2 ↔ canonicalOrder E Y ≠ 1 := by
  obtain ⟨B, F, _, _, _, _, f, hf⟩ := h
  obtain ⟨t⟩ := hf.nonempty_ellipticCoordinates
  rw [t.canonicalOrder_eq hE, ne_eq, orderOf_eq_one_iff]
  exact t.firstBettiNumber_eq_two_iff

theorem canonicalOrder_pos : 0 < canonicalOrder E Y := by
  have := h.canonicalOrder_cases hE
  omega

theorem canonicalOrder_dvd_twelve : canonicalOrder E Y ∣ 12 := by
  rcases h.canonicalOrder_cases hE with hd|hd|hd|hd|hd <;> rw [hd] <;> decide

theorem finrank_canonicalPower (m : ℤ) :
    finrank ℂ (canonicalPower E Y m) = if (canonicalOrder E Y : ℤ) ∣ m then 1 else 0 :=
  finrank_canonicalPower_of_order E Y (h.canonicalOrder_pos hE) m

theorem kodairaDimension_eq_zero : kodairaDimension E Y = 0 := by
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [hE]; decide)
  exact kodairaDimension_eq_zero_of_torsion E Y (h.canonicalOrder_pos hE)
    ((mem_trivialDegrees_iff_order_dvd E Y _).mpr (dvd_refl _))

end HasEllipticBundle

omit [T2Space Y] in
theorem IsPrimaryKodairaSurface.canonicalOrder_eq_one (h : IsPrimaryKodairaSurface E Y) :
    canonicalOrder E Y = 1 := by
  have := h.1.hausdorff
  have := h.1.connected
  have := h.1.compact
  by_contra hn
  have hb := (h.2.2.firstBettiNumber_eq_two_iff_order h.1.dimension).mpr hn
  rw [h.2.1] at hb
  norm_num at hb

omit [T2Space Y] in
theorem IsBiellipticSurface.canonicalOrder_cases (h : IsBiellipticSurface E Y) :
    canonicalOrder E Y = 2 ∨ canonicalOrder E Y = 3 ∨ canonicalOrder E Y = 4 ∨
    canonicalOrder E Y = 6 := by
  have := h.1.hausdorff
  have := h.1.connected
  have := h.1.compact
  exact (h.2.2.canonicalOrder_cases h.1.dimension).resolve_left
    ((h.2.2.firstBettiNumber_eq_two_iff_order h.1.dimension).mp h.2.1)

end ComplexGeometry

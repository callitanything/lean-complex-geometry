module

import ComplexGeometry.Surface.EllipticBundle.GlobalShear
import ComplexGeometry.Topology.Lattice.AffineCocycle
public import ComplexGeometry.Surface.EllipticBundle.Character
public import ComplexGeometry.Surface.EllipticBundle.FiberOrigin

/-!
# Affine periods for elliptic bundles with translation monodromy
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry.EllipticCoordinates

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [T2Space Y]
  {B F : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology F]
  [IsZLattice ℝ B] [IsZLattice ℝ F] {f : Y → EllipticQuotient B}
  (t : EllipticCoordinates E B F f)

theorem exists_affine_periods (h : t.linearCharacter = 1) :
    ∃ (b : ℂ → ℂ) (c : ℂ) (q : B → ℂ), Continuous b ∧
      ∀ (u : B) (z w : ℂ), t.shifted b (z + u, w + (c * star (u : ℂ) * z + q u)) =
        t.shifted b (z, w) := by
  choose g hg using fun u : B ↦ t.displacement_surjective (Multiplicative.ofAdd u)
  let a := fun (u : B) (z : ℂ) ↦ (g u • (z, (0 : ℂ))).2
  have ha (u : B) : Continuous (a u) :=
    ((continuous_const_smul (g u)).comp (continuous_id.prodMk continuous_const)).snd
  have he (u : B) (z w : ℂ) : t.proj (z + u, w + a u z) = t.proj (z, w) := by
    have hs : t.slope (g u) 0 = 1 := by rw [← t.linearCharacter_apply, h]; rfl
    have hm : g u • (z, w) = (z + u, w + a u z) := by
      apply Prod.ext
      · rw [t.fst_smul, hg, add_comm]
        rfl
      · rw [t.snd_smul, hs, one_mul]
    rw [← hm]
    exact deck.proj_smul (g u) _
  have hk (u v : B) (z : ℂ) : a u (z + v) + a v z - a (u + v) z ∈ F := by
    apply (t.vertical_eq_iff (z + (u + v : B)) _ _).mp
    rw [Submodule.coe_add, add_comm (u : ℂ), ← add_assoc, add_comm (a u _), he]
    rw [add_assoc z, add_comm (v : ℂ), ← Submodule.coe_add]
    simpa only [zero_add] using (he v z 0).trans (he (u + v) z 0).symm
  obtain ⟨b, c, q, hb, hq⟩ := exists_affine_lattice_correction a ha hk
  refine ⟨b, c, q, hb, fun u z w ↦ ?_⟩
  change t.proj (z + u, w + _ + b (z + u)) = t.proj (z, w + b z)
  rw [add_right_comm, add_assoc, hq, ← add_assoc, he]

theorem exists_holomorphic_shift (j : E ≃L[ℂ] ℂ × ℂ) (h : t.linearCharacter = 1) :
    ∃ (b : ℂ → ℂ) (c : ℂ) (q : B → ℂ), Continuous b ∧
      IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ (t.shifted b) ∧
      ∀ (u : B) (z w : ℂ), t.shifted b (z + u, w + (c * star (u : ℂ) * z + q u)) =
        t.shifted b (z, w) := by
  obtain ⟨b, c, q, hb, he⟩ := t.exists_affine_periods h
  obtain ⟨v, L, hv, hp, hd⟩ := exists_global_shear B (t.exists_fiberOrigin_shifted j hb)
    (fun u hu ↦ ⟨fun z ↦ c * star u * z + q ⟨u, hu⟩, by fun_prop, he ⟨u, hu⟩⟩)
  let a := fun z ↦ b z - (v z + L z)
  refine ⟨a, c, fun u ↦ q u + L u, hb.sub (hv.add L.continuous), ?_, ?_⟩
  · have hh : t.shifted a = (t.shifted b ∘ (shear j (fun z ↦ v z + L z)).symm) ∘ j.symm := by
      funext x
      simp only [a, comp_apply, shear, Equiv.coe_fn_symm_mk, ContinuousLinearEquiv.apply_symm_apply,
        shifted]
      congr 2
      ring
    rw [hh]
    exact fun x ↦ (j.symm.toDiffeomorph.isLocalDiffeomorph x).comp _ _ (hd _)
  intro u z w
  have hh := he u z (w - (v z + L z))
  simp only [shifted, a, hp u z, map_add] at hh ⊢
  convert hh using 3 <;> ring

end ComplexGeometry.EllipticCoordinates

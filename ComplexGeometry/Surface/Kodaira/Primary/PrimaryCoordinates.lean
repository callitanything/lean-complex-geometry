module

public import ComplexGeometry.Surface.Kodaira.Presentation
import ComplexGeometry.Surface.EllipticBundle.Period.AffinePeriods
public import ComplexGeometry.Surface.EllipticBundle.Character
public import ComplexGeometry.Surface.EllipticBundle.FiberOrigin
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Holomorphic affine coordinates for primary Kodaira surfaces
-/

@[expose] public noncomputable section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

/-- Periods detected on a single fiber, together with horizontal lifts. -/
structure HasAffinePeriods {Y : Type*} (P : ℂ × ℂ → Y) (B F : Submodule ℤ ℂ)
    (c : ℂ) (q : B → ℂ) : Prop where
  horizontal : ∀ x y, P x = P y → x.1 - y.1 ∈ B
  vertical : ∀ z w v : ℂ, P (z, w) = P (z, v) ↔ w - v ∈ F
  shift : ∀ (u : B) (z w : ℂ), P (z + u, w + (c * star (u : ℂ) * z + q u)) = P (z, w)

variable {E Y : Type*} {P : ℂ × ℂ → Y}
  {B F : Submodule ℤ ℂ} {c : ℂ} {q : B → ℂ}

namespace HasAffinePeriods

variable (h : HasAffinePeriods P B F c q)

include h in
theorem integral (u v : B) :
    c * star (u : ℂ) * (v : ℂ) + q u + q v - q (u + v) ∈ F := by
  have hh := h.shift u v (q v)
  have hv := h.shift v 0 0
  have hw := h.shift (u + v) 0 0
  simp only [mul_zero, zero_add] at hv hw
  rw [add_comm (v : ℂ), ← Submodule.coe_add, hv] at hh
  rw [add_comm (_ + q u)]
  exact (h.vertical _ _ _).mp (hh.trans hw.symm)

variable [DiscreteTopology B] [DiscreteTopology F] [IsZLattice ℝ B] [IsZLattice ℝ F]

def data : KodairaData := ⟨B, F, c, q, h.integral⟩

theorem orbits (x y : ℂ × ℂ) : P x = P y ↔ ∃ g : h.data.Shift, g • x = y := by
  constructor
  · intro he
    let u : B := ⟨_, h.horizontal y x he.symm⟩
    have hu : x.1 + (u : ℂ) = y.1 := add_sub_cancel _ _
    have hs := h.shift u x.1 x.2
    rw [hu] at hs
    have hv := (h.vertical y.1 y.2 _).mp (he.symm.trans hs.symm)
    let v := y.2 - x.2 - c * star (u : ℂ) * x.1
    have hm : v - q u ∈ F := by
      convert hv using 1
      unfold v
      ring
    refine ⟨⟨u, v, hm⟩, Prod.ext hu ?_⟩
    change x.2 + (c * star (u : ℂ) * x.1 + v) = y.2
    unfold v
    ring
  rintro ⟨g, rfl⟩
  rw [KodairaData.smul_apply]
  change P x = P (x.1 + g.u, x.2 + (c * star (g.u : ℂ) * x.1 + g.v))
  have hs := h.shift g.u x.1 x.2
  apply Eq.symm
  refine Eq.trans ?_ hs
  apply (h.vertical _ _ _).mpr
  rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  exact g.mem

end HasAffinePeriods

variable [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  [T2Space Y] [DiscreteTopology B] [DiscreteTopology F] [IsZLattice ℝ B] [IsZLattice ℝ F]
  {f : Y → EllipticQuotient B}

namespace EllipticCoordinates

variable (t : EllipticCoordinates E B F f)

omit [T2Space Y] [IsZLattice ℝ B] [IsZLattice ℝ F] in
theorem hasAffinePeriods {b : ℂ → ℂ} (h : ∀ (u : B) (z w : ℂ),
    t.shifted b (z + u, w + (c * star (u : ℂ) * z + q u)) = t.shifted b (z, w)) :
    HasAffinePeriods (t.shifted b) B F c q := by
  refine ⟨?_, ?_, h⟩
  · intro x y he
    apply (translationProjection_eq_iff B).mp
    simpa only [shifted, t.base] using congrArg f he
  · intro z w v
    simp only [shifted, t.vertical_eq_iff, add_sub_add_right_eq_sub]

omit [T2Space Y] [IsZLattice ℝ B] [IsZLattice ℝ F] in
theorem shifted_surjective (b : ℂ → ℂ) : Surjective (t.shifted b) := by
  intro y
  obtain ⟨x, rfl⟩ := t.surjective y
  exact ⟨(x.1, x.2 - b x.1), by simp [shifted]⟩

theorem exists_affine_presentation (hE : finrank ℂ E = 2) (h : t.linearCharacter = 1) :
    ∃ (b : ℂ → ℂ) (c : ℂ) (q : B → ℂ) (ha : HasAffinePeriods (t.shifted b) B F c q),
      Continuous b ∧ ha.data.IsPresentation E (t.shifted b) := by
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [hE]; decide)
  obtain ⟨e⟩ : Nonempty (E ≃ₗ[ℂ] ℂ × ℂ) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp [finrank_prod, hE])
  obtain ⟨b, c, q, hb, hd, hs⟩ := t.exists_holomorphic_shift e.toContinuousLinearEquiv h
  have ha := t.hasAffinePeriods hs
  exact ⟨b, c, q, ha, hb, hd, t.shifted_surjective b, ha.orbits⟩

end EllipticCoordinates

end ComplexGeometry

module

public import ComplexGeometry.Surface.Bielliptic.Group.Deck
import ComplexGeometry.Topology.Covering.Deck.LiftedDeck

/-!
# The horizontal and vertical subgroups in a product presentation
-/

@[expose] public noncomputable section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry.BiellipticData.IsPresentation

variable {n m : ℕ} {d : BiellipticData n m} {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  {π : d.Product → Y} (h : d.IsPresentation E π)

/-- The translation induced on the horizontal coordinate. -/
def displacement : deck (π ∘ d.project) →* Multiplicative (horizontalPeriods (π ∘ d.project)) where
  toFun g := .ofAdd ⟨(g • (0 : ℂ × ℂ)).1, horizontalPeriods_of_deck_shift (h.fst_smul g)⟩
  map_one' := Multiplicative.ext (Subtype.ext (by
    change ((1 : deck (π ∘ d.project)) • (0 : ℂ × ℂ)).1 = 0
    rw [one_smul]; rfl))
  map_mul' g f := Multiplicative.ext (Subtype.ext (by
    change ((g * f) • (0 : ℂ × ℂ)).1 = (g • (0 : ℂ × ℂ)).1 + (f • (0 : ℂ × ℂ)).1
    rw [mul_smul, h.fst_smul g, add_comm]))

/-- The vertical translations by periods of the fiber. -/
def vertical : Multiplicative d.fiber →* deck (π ∘ d.project) where
  toFun w := ⟨Homeomorph.addLeft (0, w.toAdd.val), by
    funext x
    change (π ∘ d.project) ((0, w.toAdd.val) + x) = (π ∘ d.project) x
    rcases x with ⟨z, t⟩
    rw [Prod.mk_add_mk, zero_add, h.vertical_iff, add_sub_cancel_right]
    exact w.toAdd.property⟩
  map_one' := Subtype.ext (Homeomorph.ext fun z ↦ zero_add z)
  map_mul' v w := Subtype.ext (Homeomorph.ext (fun z ↦ by
    change ((0, v.toAdd.val + w.toAdd.val) : ℂ × ℂ) + z =
      (0, v.toAdd.val) + ((0, w.toAdd.val) + z)
    rw [← add_assoc, Prod.mk_add_mk (a₁ := (0 : ℂ)) (a₂ := (0 : ℂ)), zero_add]))

theorem vertical_smul (w : Multiplicative d.fiber) (x : ℂ × ℂ) :
    h.vertical w • x = (0, w.toAdd.val) + x := rfl

theorem vertical_injective : Injective h.vertical := by
  intro a b hab
  have he := congrArg (fun g : deck (π ∘ d.project) ↦ g • (0 : ℂ × ℂ)) hab
  simp only [h.vertical_smul, add_zero] at he
  exact Multiplicative.ext (Subtype.ext (congrArg Prod.snd he))

theorem displacement_surjective : Surjective h.displacement := by
  intro a
  obtain ⟨w, hw⟩ := exists_shift_of_mem_horizontalPeriods a.toAdd.property
  obtain ⟨g, hg, _⟩ := existsUnique_smul_of_quotient h.universal _ _ hw.symm
  exact ⟨g, Multiplicative.ext (Subtype.ext (congrArg Prod.fst hg))⟩

theorem ker_displacement : h.displacement.ker = h.vertical.range := by
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro he
    have hx : (g • (0 : ℂ × ℂ)).1 = 0 :=
      congrArg (fun a : Multiplicative (horizontalPeriods (π ∘ d.project)) ↦ a.toAdd.val) he
    let w := (g • (0 : ℂ × ℂ)).2
    have hpair : g • (0 : ℂ × ℂ) = (0, w) := Prod.ext hx rfl
    have hh : (π ∘ d.project) (0, w) = (π ∘ d.project) (0, 0) := by
      rw [← hpair]; exact deck.proj_smul g 0
    have hw : w ∈ d.fiber := by simpa using (h.vertical_iff 0 w 0).mp hh
    refine ⟨.ofAdd ⟨w, hw⟩, h.universal.isCancelSMul.right_cancel' _ _ 0 ?_⟩
    rw [h.vertical_smul, add_zero, hpair]
    rfl
  · rintro ⟨v, rfl⟩
    apply Multiplicative.ext
    apply Subtype.ext
    change (h.vertical v • (0 : ℂ × ℂ)).1 = 0
    rw [h.vertical_smul, add_zero]

end ComplexGeometry.BiellipticData.IsPresentation

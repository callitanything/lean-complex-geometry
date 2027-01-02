module

public import ComplexGeometry.Surface.EllipticBundle.Coordinates
import ComplexGeometry.Topology.Covering.Deck.LiftedDeck
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The fundamental group extension of an elliptic bundle

The group of deck transformations projects onto the base lattice by
the first displacement. Its kernel is exactly the group of translations
by the fiber lattice.
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.EllipticCoordinates

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]
  {B F : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology F]
  {f : Y → EllipticQuotient B} (t : EllipticCoordinates E B F f)

theorem fst_sub_mem (g : deck t.proj) (x : ℂ × ℂ) : (g • x).1 - x.1 ∈ B := by
  rw [← translationProjection_eq_iff, ← t.base (g • x), ← t.base x, deck.proj_smul g x]

theorem fst_zero_mem (g : deck t.proj) : (g • (0 : ℂ × ℂ)).1 ∈ B := by
  simpa using t.fst_sub_mem g 0

theorem fst_eq_add (g : deck t.proj) (x : ℂ × ℂ) :
    (g • x).1 = (g • (0 : ℂ × ℂ)).1 + x.1 := by
  let v := (g • (0 : ℂ × ℂ)).1
  have hg : Continuous (fun z : ℂ × ℂ ↦ (g • z).1) := (continuous_const_smul g).fst
  have hv : Continuous (fun z : ℂ × ℂ ↦ v + z.1) := continuous_const.add continuous_fst
  refine congrFun ((isCoveringMap_translationProjection B).eq_of_comp_eq hg hv ?_ 0 ?_) x
  · funext z
    apply (translationProjection_eq_iff B).mpr
    rw [sub_add_eq_sub_sub_swap]
    exact B.sub_mem (t.fst_sub_mem g z) (t.fst_zero_mem g)
  · exact (add_zero _).symm

/-- The horizontal displacement of a deck transformation. -/
def displacement : deck t.proj →* Multiplicative B where
  toFun g := Multiplicative.ofAdd ⟨(g • (0 : ℂ × ℂ)).1, t.fst_zero_mem g⟩
  map_one' := Multiplicative.ext (Subtype.ext (by
    change ((1 : deck t.proj) • (0 : ℂ × ℂ)).1 = 0
    rw [one_smul]; rfl))
  map_mul' g h := Multiplicative.ext (Subtype.ext (by
    change ((g * h) • (0 : ℂ × ℂ)).1 = (g • (0 : ℂ × ℂ)).1 + (h • (0 : ℂ × ℂ)).1
    rw [mul_smul, t.fst_eq_add g]))

theorem fst_smul (g : deck t.proj) (x : ℂ × ℂ) :
    (g • x).1 = (t.displacement g).toAdd.val + x.1 := t.fst_eq_add g x

/-- The inclusion of the vertical lattice in the deck group. -/
def vertical : Multiplicative F →* deck t.proj where
  toFun w := ⟨Homeomorph.addLeft (0, w.toAdd.val), by
    funext z
    change t.proj ((0, w.toAdd.val) + z) = t.proj z
    rcases z with ⟨x, y⟩
    rw [Prod.mk_add_mk, zero_add, t.vertical_eq_iff, add_sub_cancel_right]
    exact w.toAdd.property⟩
  map_one' := Subtype.ext (Homeomorph.ext (fun z ↦ zero_add z))
  map_mul' v w := Subtype.ext (Homeomorph.ext (fun z ↦ by
    change ((0, v.toAdd.val + w.toAdd.val) : ℂ × ℂ) + z =
      (0, v.toAdd.val) + ((0, w.toAdd.val) + z)
    rw [← add_assoc, Prod.mk_add_mk (a₁ := (0 : ℂ)) (a₂ := (0 : ℂ)), zero_add]))

theorem vertical_smul (v : Multiplicative F) (x : ℂ × ℂ) :
    t.vertical v • x = (0, v.toAdd.val) + x := rfl

theorem vertical_injective : Injective t.vertical := by
  intro a b h
  have he := congrArg (fun g : deck t.proj ↦ g • (0 : ℂ × ℂ)) h
  simp only [t.vertical_smul, add_zero] at he
  exact Multiplicative.ext (Subtype.ext (congrArg Prod.snd he))

variable [IsZLattice ℝ F] [T2Space Y]

theorem displacement_surjective : Surjective t.displacement := by
  intro u
  have hb : f (t.proj 0) = translationProjection B u.toAdd.val := by
    rw [t.base]
    exact ((translationProjection_eq_iff B).mpr (by simp)).symm
  obtain ⟨w, hw⟩ := t.exists_fiber_preimage hb
  obtain ⟨g, hg, _⟩ := existsUnique_smul_of_quotient t.quotient _ _ hw.symm
  exact ⟨g, Multiplicative.ext (Subtype.ext (congrArg Prod.fst hg))⟩

theorem ker_displacement : t.displacement.ker = t.vertical.range := by
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro he
    have hx : (g • (0 : ℂ × ℂ)).1 = 0 :=
      congrArg (fun a : Multiplicative B ↦ a.toAdd.val) he
    let w := (g • (0 : ℂ × ℂ)).2
    have hpair : g • (0 : ℂ × ℂ) = (0, w) := Prod.ext hx rfl
    have hh : t.proj (0, w) = t.proj (0, 0) := hpair ▸ deck.proj_smul g (0 : ℂ × ℂ)
    have hw : w ∈ F := by simpa using (t.vertical_eq_iff 0 w 0).mp hh
    refine ⟨Multiplicative.ofAdd ⟨w, hw⟩, t.quotient.isCancelSMul.right_cancel' _ _ 0 ?_⟩
    rw [t.vertical_smul, add_zero, hpair]
    rfl
  · rintro ⟨v, rfl⟩
    apply Multiplicative.ext
    apply Subtype.ext
    change (t.vertical v • (0 : ℂ × ℂ)).1 = 0
    rw [t.vertical_smul, add_zero]

end ComplexGeometry.EllipticCoordinates

module

public import ComplexGeometry.Surface.Inoue.Map.Maps
public import ComplexGeometry.Topology.Covering.Quotient.EquivariantDegree

/-!
# Degree and conjugation for maps of triangular quotients
-/

@[expose] public noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {H K : Subgroup UpperAffine} {A : UpperAffine}

namespace UpperAffine.MapsGroup

def conjugation (h : A.MapsGroup H K) : H →* K where
  toFun g := ⟨_, h _ g.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g k := Subtype.ext (show A * (g.val * k.val) * A⁻¹ =
    A * g.val * A⁻¹ * (A * k.val * A⁻¹) by group)

theorem conjugation_injective (h : A.MapsGroup H K) : Injective h.conjugation := by
  intro x y he
  exact Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val he)))

theorem conjugation_smul (h : A.MapsGroup H K) (g : H) (x : InouePlane) :
    A • (g • x) = h.conjugation g • (A • x) := by
  change A • (g.val • x) = (A * g.val * A⁻¹) • (A • x)
  rw [mul_smul, inv_smul_smul, mul_smul]

theorem index_eq_one_iff (h : A.MapsGroup H K) :
    h.conjugation.range.index = 1 ↔ (A⁻¹).MapsGroup K H := by
  rw [Subgroup.index_eq_one, MonoidHom.range_eq_top]
  constructor
  · intro hs k hk
    obtain ⟨g, hg⟩ := hs ⟨k, hk⟩
    have he : A * g.val * A⁻¹ = k := congrArg Subtype.val hg
    rw [← he, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, mul_assoc,
      inv_mul_cancel, mul_one]
    exact g.property
  intro hi k
  refine ⟨⟨_, hi _ k.property⟩, Subtype.ext ?_⟩
  change A * (A⁻¹ * k.val * (A⁻¹)⁻¹) * A⁻¹ = k.val
  group

end UpperAffine.MapsGroup

namespace InouePresentation

variable {X Y E D : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup D] [NormedSpace ℂ D]
  [ChartedSpace E X] [ChartedSpace D Y] {p : InouePlane → X} {q : InouePlane → Y}
  (hp : InouePresentation E H p) (hq : InouePresentation D K q)

include hp hq

theorem card_fibre (h : A.MapsGroup H K) {f : X → Y}
    (he : q ∘ A.toDiffeomorph = f ∘ p) (y : Y) :
    Nat.card {x // f x = y} = h.conjugation.range.index :=
  card_fibre_of_equivariant_lift hp.quotient hq.quotient A.toDiffeomorph.toEquiv
    h.conjugation h.conjugation_smul he y

theorem exists_biholomorphism (h : A.MapsGroup H K) (hi : (A⁻¹).MapsGroup K H) :
    ∃ e : X ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, D)⟯ Y, q ∘ A.toDiffeomorph = e ∘ p := by
  obtain ⟨f, hf, _⟩ := hp.descend hq h
  obtain ⟨g, hg, _⟩ := hq.descend hp hi
  have h₁ (x : InouePlane) : f (p x) = q (A • x) := (congrFun hf _).symm
  have h₂ (y : InouePlane) : g (q y) = p (A⁻¹ • y) := (congrFun hg _).symm
  have hl : LeftInverse g f := by
    intro x
    obtain ⟨z, rfl⟩ := hp.quotient.surjective x
    rw [h₁, h₂, inv_smul_smul]
  have hr : RightInverse g f := by
    intro y
    obtain ⟨z, rfl⟩ := hq.quotient.surjective y
    rw [h₂, h₁, smul_inv_smul]
  exact ⟨⟨⟨f, g, hl, hr⟩, (hp.local_of_affine hq hf).2.contMDiff,
    (hq.local_of_affine hp hg).2.contMDiff⟩, hf⟩

end InouePresentation

end ComplexGeometry

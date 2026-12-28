module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Abelianizing a group with a free lattice quotient
-/

public section

open Function

namespace ComplexGeometry

theorem split_abelianization_of_subgroup {G : Type*} [Group G] {B F : Submodule ℤ ℂ}
    [DiscreteTopology B] [IsZLattice ℝ B]
    (i : Multiplicative F →* G)
    (p : G →* Multiplicative B) (hp : Surjective p) (he : p.ker = i.range)
    (H : AddSubgroup F) (hv : ∀ v : F, i (.ofAdd v) ∈ commutator G ↔ v ∈ H) :
    Nonempty (Additive (Group.Abelianization G) ≃+ B × (F ⧸ H)) := by
  classical
  let k : F →+ Additive (Group.Abelianization G) :=
    (Group.Abelianization.of.comp i).toAdditive
  have hk : k.ker = H := by
    ext f
    change Group.Abelianization.of (i (.ofAdd f)) = 1 ↔ _
    rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of, hv]
  let e : (F ⧸ H) ≃+ k.range :=
    (QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
      (QuotientAddGroup.quotientKerEquivRange k)
  let r : (F ⧸ H) →ₗ[ℤ] Additive (Group.Abelianization G) :=
    (k.range.subtype.comp e.toAddMonoidHom).toIntLinearMap
  let q : Additive (Group.Abelianization G) →ₗ[ℤ] B :=
    (Group.Abelianization.lift p).toAdditiveLeft.toIntLinearMap
  have hr : Injective r := fun x y hxy => e.injective (Subtype.ext hxy)
  have hqk (f : F) : q (k f) = 0 := by
    have hh : i (Multiplicative.ofAdd f) ∈ p.ker := by
      rw [he]
      exact ⟨Multiplicative.ofAdd f, rfl⟩
    exact hh
  have hqr (x : F ⧸ H) : q (r x) = 0 := by
    obtain ⟨f, hf⟩ := (e x).property
    change q (e x).val = 0
    rw [← hf]
    exact hqk f
  have hq : Surjective q := by
    intro b
    obtain ⟨g, hg⟩ := hp (Multiplicative.ofAdd b)
    exact ⟨Additive.ofMul (Group.Abelianization.of g), hg⟩
  let : Module.Free ℤ B := ZLattice.module_free ℝ B
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  have hs' (b : B) : q (s b) = b := LinearMap.congr_fun hs b
  let t : (F ⧸ H) × B →ₗ[ℤ] Additive (Group.Abelianization G) :=
    r.comp (LinearMap.fst ℤ _ _) + s.comp (LinearMap.snd ℤ _ _)
  have ht : Bijective t := by
    constructor
    · intro ⟨f, b⟩ ⟨f', b'⟩ heq
      have hb : b = b' := by
        have hh := congrArg q heq
        simpa [t, hqr, hs'] using hh
      subst b'
      have hf : f = f' := hr (by simpa [t] using heq)
      subst f'
      rfl
    · intro x
      let y := x - s (q x)
      have hy : q y = 0 := by simp [y, hs']
      obtain ⟨g, hg⟩ := Group.Abelianization.surjective_of G (Additive.toMul y)
      have hgp : p g = 1 := by
        change q y = 0 at hy
        change Group.Abelianization.of g = Additive.toMul y at hg
        simpa [q, ← hg] using hy
      have hgker : g ∈ p.ker := hgp
      rw [he] at hgker
      obtain ⟨f, hf⟩ := hgker
      have hyk : k f.toAdd = y := by
        change Group.Abelianization.of (i f) = Additive.toMul y
        rw [hf, hg]
      have hyr : y ∈ k.range := ⟨f.toAdd, hyk⟩
      let z : k.range := ⟨y, hyr⟩
      refine ⟨(e.symm z, q x), ?_⟩
      change r (e.symm z) + s (q x) = x
      have hrz : r (e.symm z) = y := by simp [r, z]
      rw [hrz]
      exact sub_add_cancel x (s (q x))
  exact ⟨(LinearEquiv.ofBijective t ht).symm.toAddEquiv.trans AddEquiv.prodComm⟩

theorem split_abelianization_of_period {G : Type*} [Group G] {B F : Submodule ℤ ℂ}
    [DiscreteTopology B] [IsZLattice ℝ B]
    (i : Multiplicative F →* G) (hi : Injective i)
    (p : G →* Multiplicative B) (hp : Surjective p) (he : p.ker = i.range)
    (v : F) (hv : commutator G = Subgroup.zpowers (i (.ofAdd v))) :
    Nonempty (Additive (Group.Abelianization G) ≃+ B × (F ⧸ AddSubgroup.zmultiples v)) := by
  refine split_abelianization_of_subgroup i p hp he _ (fun f ↦ ?_)
  rw [hv, Subgroup.mem_zpowers_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    apply hi
    change i (Multiplicative.ofAdd v ^ z) = i (Multiplicative.ofAdd f)
    rw [map_zpow]
    exact hz
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [← map_zpow]
    exact congrArg i (congrArg Multiplicative.ofAdd hz)

end ComplexGeometry

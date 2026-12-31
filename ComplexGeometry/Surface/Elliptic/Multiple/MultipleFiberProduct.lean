module

public import ComplexGeometry.Divisor.Factorization.DisjointPresentation
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberValues

/-!
# From separate fiber factorizations to the global isomorphism
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)

theorem multipleFiberSection_zero_iff (x : X) :
    (multipleFiberSection hp hs).val x = 0 ↔ p x ∈ multipleFiberValues hp hs := by
  classical
  let := (finite_multipleFiberValues hp hs).fintype
  unfold multipleFiberSection
  rw [weightedSection_apply,Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨b,_,hb⟩
    have hz := (primitiveFiberSection_zero_iff hp hs b.val x).mp
      (eq_zero_of_pow_eq_zero hb)
    rw [hz]
    exact b.property
  · intro hx
    let b : ↥(multipleFiberValues hp hs) := ⟨p x,hx⟩
    exact ⟨b,Finset.mem_univ b,by rw [(primitiveFiberSection_zero_iff hp hs b.val x).mpr rfl,
      zero_pow (multipleFiberWeight_pos hp hs b).ne']⟩

variable {κ : Type*} {A : LineCocycle E X κ} {u : A.sections}
  (hf : ∀ b : B, ∃ f : ((primitiveFiberLine hp hs b).power
      (↑(fiberMultiplicity hp hs b - 1 : ℕ))).Hom A,
    f.mapSections ((primitiveFiberLine hp hs b).powSection (primitiveFiberSection hp hs b)
      (fiberMultiplicity hp hs b - 1)) = u ∧ ∀ x, p x = b → f.val x ≠ 0)

include hf

theorem nonzero_off_multipleFiberValues (x : X) (hx : p x ∉ multipleFiberValues hp hs) :
    u.val x ≠ 0 := by
  obtain ⟨f,he,hn⟩ := hf (p x)
  have hz : fiberMultiplicity hp hs (p x) - 1 = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hx)
  rw [← he,Hom.mapSections_apply,powSection_apply]
  have heq : (primitiveFiberSection hp hs (p x)).val x ^ (fiberMultiplicity hp hs (p x) - 1) = 1 := by
    rw [hz,pow_zero]
  rw [heq,mul_one]
  exact hn x rfl

/-- The simultaneous line isomorphism carries the product of the
primitive fiber equations to the prescribed section. -/
theorem exists_multipleFiberIso :
    ∃ e : (multipleFiberLine hp hs).Iso A,
      e.sectionsEquiv (multipleFiberSection hp hs) = u := by
  let := (finite_multipleFiberValues hp hs).fintype
  apply presents_of_disjoint_factors
    (L := fun b : ↥(multipleFiberValues hp hs) ↦ primitiveFiberLine hp hs b.val)
    (s := fun b ↦ primitiveFiberSection hp hs b.val) (m := multipleFiberWeight hp hs)
    (fun b ↦ (compact_primitiveFiberSection hp hs b.val).dense)
  · intro b x hx c hne hz
    apply hne
    exact Subtype.ext (((primitiveFiberSection_zero_iff hp hs c.val x).mp hz).symm.trans
      ((primitiveFiberSection_zero_iff hp hs b.val x).mp hx))
  · intro x hx
    apply nonzero_off_multipleFiberValues hp hs hf
    intro hb
    exact hx ⟨p x,hb⟩ ((primitiveFiberSection_zero_iff hp hs (p x) x).mpr rfl)
  · intro b
    obtain ⟨f,he,hn⟩ := hf b.val
    exact ⟨f,he,fun x hx ↦ hn x ((primitiveFiberSection_zero_iff hp hs b.val x).mp hx)⟩

end ComplexGeometry

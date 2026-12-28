module

public import ComplexGeometry.Divisor.Factorization.DisjointPresentation
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFibreValues

/-!
# From separate fibre factorizations to the global isomorphism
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

theorem multipleFibreSection_zero_iff (x : X) :
    (multipleFibreSection hp hs).val x = 0 ↔ p x ∈ multipleFibreValues hp hs := by
  classical
  let := (finite_multipleFibreValues hp hs).fintype
  unfold multipleFibreSection
  rw [weightedSection_apply,Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨b,_,hb⟩
    have hz := (primitiveFibreSection_zero_iff hp hs b.val x).mp
      (eq_zero_of_pow_eq_zero hb)
    rw [hz]
    exact b.property
  · intro hx
    let b : ↥(multipleFibreValues hp hs) := ⟨p x,hx⟩
    exact ⟨b,Finset.mem_univ b,by rw [(primitiveFibreSection_zero_iff hp hs b.val x).mpr rfl,
      zero_pow (multipleFibreWeight_pos hp hs b).ne']⟩

variable {κ : Type*} {A : LineCocycle E X κ} {u : A.sections}
  (hf : ∀ b : B, ∃ f : ((primitiveFibreLine hp hs b).power
      (↑(fibreMultiplicity hp hs b - 1 : ℕ))).Hom A,
    f.mapSections ((primitiveFibreLine hp hs b).powSection (primitiveFibreSection hp hs b)
      (fibreMultiplicity hp hs b - 1)) = u ∧ ∀ x, p x = b → f.val x ≠ 0)

include hf

theorem nonzero_off_multipleFibreValues (x : X) (hx : p x ∉ multipleFibreValues hp hs) :
    u.val x ≠ 0 := by
  obtain ⟨f,he,hn⟩ := hf (p x)
  have hz : fibreMultiplicity hp hs (p x) - 1 = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hx)
  rw [← he,Hom.mapSections_apply,powSection_apply]
  have heq : (primitiveFibreSection hp hs (p x)).val x ^ (fibreMultiplicity hp hs (p x) - 1) = 1 := by
    rw [hz,pow_zero]
  rw [heq,mul_one]
  exact hn x rfl

/-- The simultaneous line isomorphism carries the product of the
primitive fibre equations to the prescribed section. -/
theorem exists_multipleFibreIso :
    ∃ e : (multipleFibreLine hp hs).Iso A,
      e.sectionsEquiv (multipleFibreSection hp hs) = u := by
  let := (finite_multipleFibreValues hp hs).fintype
  apply presents_of_disjoint_factors
    (L := fun b : ↥(multipleFibreValues hp hs) ↦ primitiveFibreLine hp hs b.val)
    (s := fun b ↦ primitiveFibreSection hp hs b.val) (m := multipleFibreWeight hp hs)
    (fun b ↦ (compact_primitiveFibreSection hp hs b.val).dense)
  · intro b x hx c hne hz
    apply hne
    exact Subtype.ext (((primitiveFibreSection_zero_iff hp hs c.val x).mp hz).symm.trans
      ((primitiveFibreSection_zero_iff hp hs b.val x).mp hx))
  · intro x hx
    apply nonzero_off_multipleFibreValues hp hs hf
    intro hb
    exact hx ⟨p x,hb⟩ ((primitiveFibreSection_zero_iff hp hs (p x) x).mpr rfl)
  · intro b
    obtain ⟨f,he,hn⟩ := hf b.val
    exact ⟨f,he,fun x hx ↦ hn x ((primitiveFibreSection_zero_iff hp hs b.val x).mp hx)⟩

end ComplexGeometry

module

public import ComplexGeometry.Surface.Elliptic.Multiple.TypeConstraint

/-! # Classification of fibers of a relatively minimal elliptic fibration -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.IsEllipticFibration
open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)

/-- The reduced support, incidence, and primitive weights of a fiber of the given type. -/
def FiberGeometry (ty : KodairaFiberType) : Prop :=
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let C := ↥(divisorComponents (fiberDivisorSection f.holomorphic b))
  let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
  (Nat.card C = 1 ∧ IrreducibleFiberShape E (p ⁻¹' {b}) ty ∧
    ∀ i, D.primitiveWeight i = 1) ∨
  (Nat.card C = 2 ∧ ∃ i j : C, i ≠ j ∧ (∀ a, a = i ∨ a = j) ∧
    SmallReducibleFiberShape E (p ⁻¹' {b}) C (fun a ↦ a.val) ty ∧
    (∀ i, D.primitiveWeight i = 1) ∧ D.componentMatrix f.dimension i j = 2) ∨
  (Nat.card C = 3 ∧ ∃ i j k : C, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    (∀ a, a = i ∨ a = j ∨ a = k) ∧
    SmallReducibleFiberShape E (p ⁻¹' {b}) C (fun a ↦ a.val) ty ∧
    (∀ i, D.primitiveWeight i = 1) ∧ D.componentMatrix f.dimension i j = 1 ∧
    D.componentMatrix f.dimension i k = 1 ∧ D.componentMatrix f.dimension j k = 1) ∨
  (4 ≤ Nat.card C ∧ ∃ kind : IntersectionMatrix.LargeGraphKind,
    kind.toKodairaFiberType = ty ∧ IntersectionMatrix.LargeGraphShape G D.primitiveWeight kind ∧
    (∀ x ∈ p ⁻¹' {b}, (∀ i j : C, x ∈ i.val → x ∈ j.val → i = j) →
      x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b})) ∧
    (∀ i j, G.Adj i j → ∃ x, i.val ∩ j.val = {x} ∧
      localIntersection (D.component i).reducedSection (D.component j).reducedSection x = 1 ∧
      Injective ((sectionDifferential (D.component i).reducedSection x).prod
        (sectionDifferential (D.component j).reducedSection x)) ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x) ∧
    ∀ (i j k l : C), i ≠ j → k ≠ l → ∀ x,
      x ∈ i.val → x ∈ j.val → x ∈ k.val → x ∈ l.val →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k))

omit [CompactSpace X] in
/-- The type is independent of all component and local-coordinate choices. -/
theorem fiberGeometry_unique {a c : KodairaFiberType}
    (ha : f.FiberGeometry b a) (hc : f.FiberGeometry b c) : a = c := by
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  have han : IsAnalyticHypersurface E (p ⁻¹' {b}) := by
    rw [← fiberDivisor_support f.holomorphic b]
    exact D.hypersurface
  rcases ha with ⟨hca,ha,_⟩ | ⟨hca,_,_,_,_,ha,_,_⟩ |
    ⟨hca,_,_,_,_,_,_,_,ha,_,_,_,_⟩ | ⟨hca,ka,hka,ha,_⟩
  all_goals rcases hc with ⟨hcc,hc,_⟩ | ⟨hcc,_,_,_,_,hc,_,_⟩ |
    ⟨hcc,_,_,_,_,_,_,_,hc,_,_,_,_⟩ | ⟨hcc,kc,hkc,hc,_⟩
  all_goals try omega
  · exact irreducibleFiberShape_unique f.dimension han ha hc
  · exact smallReducibleFiberShape_unique ha hc
  · exact smallReducibleFiberShape_unique ha hc
  · have hk := IntersectionMatrix.LargeGraphShape.unique _ _ ha hc
    rw [hk] at hka
    exact hka.symm.trans hkc

/-- A multiple fiber has a type in the I series. -/
theorem fiberGeometry_multiple (hm : IsRelativelyMinimal E p)
    (hmult : let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
      let := D.finite.fintype
      1 < D.multiplicity) {ty : KodairaFiberType} (h : f.FiberGeometry b ty) :
    ∃ n, ty = .I n := by
  rcases h with ⟨_,hshape,_⟩ | ⟨_,_,_,_,_,hshape,_,_⟩ |
    ⟨_,_,_,_,_,_,_,_,hshape,_,_,_,_⟩ | ⟨_,kind,hkind,hshape,_⟩
  · exact f.multiple_irreducible_type b hm hmult hshape
  · exact f.multiple_small_type b hm hmult hshape
  · exact f.multiple_small_type b hm hmult hshape
  · obtain ⟨n,hn⟩ := f.multiple_large_type b hm hmult kind hshape
    exact ⟨n,hkind.symm.trans hn⟩

/-- Every relatively minimal elliptic fiber has one of the listed geometries. -/
theorem fiberGeometry_exists (hm : IsRelativelyMinimal E p) :
    ∃ ty, f.FiberGeometry b ty := by
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let C := ↥(divisorComponents (fiberDivisorSection f.holomorphic b))
  let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
  let : Nonempty C := (f.component_graph_connected b).nonempty
  have hpos : 0 < Nat.card C := Nat.card_pos
  by_cases h1 : Nat.card C = 1
  · let : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp (by
      rw [← Nat.card_eq_fintype_card]; omega)
    obtain ⟨hw,ty,hty,_⟩ := f.sole_component_unique_type_and_weights b
    exact ⟨ty,Or.inl ⟨h1,hty,fun i ↦ (hw.2 i).1⟩⟩
  · by_cases h2 : Nat.card C = 2
    · have hu : (Finset.univ : Finset C).card = 2 := by simpa [Nat.card_eq_fintype_card] using h2
      obtain ⟨i,j,hij,huniv⟩ := Finset.card_eq_two.mp hu
      have hcover (a : C) : a = i ∨ a = j := by
        have ha : a ∈ (Finset.univ : Finset C) := Finset.mem_univ a
        rw [huniv] at ha
        simpa only [Finset.mem_insert,Finset.mem_singleton] using ha
      obtain ⟨ty,⟨hty,_,hw,_,hmat⟩,_⟩ := f.two_components_unique_type b hm i j hij hcover
      exact ⟨ty,Or.inr (Or.inl ⟨h2,i,j,hij,hcover,hty,fun a ↦ (hw a).1,hmat⟩)⟩
    · by_cases h3 : Nat.card C = 3
      · have hu : (Finset.univ : Finset C).card = 3 := by simpa [Nat.card_eq_fintype_card] using h3
        obtain ⟨i,j,k,hij,hik,hjk,huniv⟩ := Finset.card_eq_three.mp hu
        have hcover (a : C) : a = i ∨ a = j ∨ a = k := by
          have ha : a ∈ (Finset.univ : Finset C) := Finset.mem_univ a
          rw [huniv] at ha
          simpa only [Finset.mem_insert,Finset.mem_singleton] using ha
        obtain ⟨ty,⟨hty,_,hw,_,hmat⟩,_⟩ := f.three_components_unique_type b hm i j k hij hik hjk hcover
        exact ⟨ty,Or.inr (Or.inr (Or.inl ⟨h3,i,j,k,hij,hik,hjk,hcover,hty,fun a ↦ (hw a).1,hmat⟩))⟩
      · have h4 : 4 ≤ Nat.card C := by omega
        obtain ⟨kind,⟨hshape,_,hregular,hnodes,hedges⟩,_⟩ := f.component_graph_large_classification b hm h4
        exact ⟨kind.toKodairaFiberType,Or.inr (Or.inr (Or.inr ⟨h4,kind,rfl,hshape,hregular,hnodes,hedges⟩))⟩

/-- A fiber has a unique type and positive multiplicity, with its component geometry and weights. -/
theorem kodaira_fiber_classification (hm : IsRelativelyMinimal E p) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    ∃! data : KodairaFiberType × ℕ,
      data.2 = D.multiplicity ∧ 0 < data.2 ∧ f.FiberGeometry b data.1 ∧
      (∀ i, D.weight i = data.2 * D.primitiveWeight i) ∧
      (∀ i, 2 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) →
        D.componentMatrix f.dimension i i = -2 ∧ (D.component i).arithmeticGenus = 0 ∧
        ∃ j : RiemannSphere → X, IsEmbeddedRationalCurve E j ∧ range j = i.val) ∧
      (1 < data.2 → ∃ n, data.1 = .I n) := by
  classical
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  obtain ⟨ty,hty⟩ := f.fiberGeometry_exists b hm
  have hpos : 0 < D.multiplicity := by
    obtain ⟨x,hx⟩ := f.surjective b
    apply D.multiplicity_pos
    refine ⟨x,?_⟩
    have : x ∈ {y | (fiberDivisorSection f.holomorphic b).val y = 0} := by
      rw [fiberDivisor_support]; exact hx
    exact this
  have hweights (i : _) : D.weight i = D.multiplicity * D.primitiveWeight i :=
    (D.multiplicity_mul_primitiveWeight i).symm
  have hcomp (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) (hcard : 2 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) := by
    let : Nontrivial ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    exact f.component_of_reducible b hm i
  refine ⟨(ty,D.multiplicity),⟨rfl,hpos,hty,hweights,hcomp,?_⟩,?_⟩
  · exact fun hmult ↦ f.fiberGeometry_multiple b hm hmult hty
  · intro other ho
    apply Prod.ext
    · exact f.fiberGeometry_unique b ho.2.2.1 hty
    · exact ho.1

end ComplexGeometry.IsEllipticFibration

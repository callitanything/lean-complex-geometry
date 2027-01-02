module

public import ComplexGeometry.Surface.Elliptic.Multiple.TypeConstraint
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
public import ComplexGeometry.Surface.Elliptic.Component.SmallFiberType
import ComplexGeometry.Surface.Elliptic.Component.FiberGraph
import ComplexGeometry.Surface.Elliptic.Component.FiberLargeClassification
import ComplexGeometry.Surface.Elliptic.Component.PairIntersection
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection

/-! # Classification of fibers of a relatively minimal elliptic fibration -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.IsEllipticFibration
open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [PreconnectedSpace X] {p : X → B} (f : IsEllipticFibration E p) (b : B)

/-- A fiber of an elliptic fibration defines a compact effective divisor. Properness and connected
fibers provide compactness of the divisor without requiring a compact total space. -/
theorem isCompactFiberDivisor : IsCompactDivisor (fiberDivisorSection f.holomorphic b) :=
  isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected

/-- The greatest common divisor of the weights of the irreducible components of the fiber. -/
@[expose] def fiberMultiplicity : ℕ :=
  let D := f.isCompactFiberDivisor b
  letI := D.finite.fintype
  D.multiplicity

/-- The weight of a fiber component after removal of the common fiber multiplicity. -/
@[expose] def fiberPrimitiveWeight
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) : ℕ :=
  let D := f.isCompactFiberDivisor b
  letI := D.finite.fintype
  D.primitiveWeight i

/-- Each fiber of an elliptic fibration over a Hausdorff curve has positive multiplicity.
The total space is assumed preconnected. -/
theorem fiberMultiplicity_pos : 0 < f.fiberMultiplicity b := by
  let D := f.isCompactFiberDivisor b
  let := D.finite.fintype
  obtain ⟨x,hx⟩ := f.surjective b
  exact D.multiplicity_pos ⟨x, (fiberDivisorSection_zero_iff f.holomorphic b x).2 hx⟩

/-- On a preconnected total space over a Hausdorff curve, each component weight is the
fiber multiplicity times its primitive weight. This also applies to nonminimal fibrations. -/
theorem fiberWeight_eq_mul_primitiveWeight
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    (f.isCompactFiberDivisor b).weight i = f.fiberMultiplicity b * f.fiberPrimitiveWeight b i := by
  let D := f.isCompactFiberDivisor b
  let := D.finite.fintype
  exact (D.multiplicity_mul_primitiveWeight i).symm

/-- The fibration multiplicity agrees with the general fiber multiplicity on a compact total
space over a nontrivial curve. -/
theorem fiberMultiplicity_eq [CompactSpace X] [Nontrivial B] :
    f.fiberMultiplicity b = ComplexGeometry.fiberMultiplicity f.holomorphic f.surjective b := by
  let := (f.isCompactFiberDivisor b).finite.fintype
  exact (ComplexGeometry.fiberMultiplicity_eq f.holomorphic f.surjective b
    (f.isCompactFiberDivisor b)).symm

variable [CompactSpace X] [T2Space X]

/-- The reduced support, incidence, and primitive weights of a fiber of the given type. -/
@[expose] def FiberGeometry (ty : KodairaFiberType) : Prop :=
  let D := f.isCompactFiberDivisor b
  let := D.finite.fintype
  let C := ↥(divisorComponents (fiberDivisorSection f.holomorphic b))
  let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
  (Nat.card C = 1 ∧ IrreducibleFiberShape E (p ⁻¹' {b}) ty ∧
    ∀ i, f.fiberPrimitiveWeight b i = 1) ∨
  (Nat.card C = 2 ∧ ∃ i j : C, i ≠ j ∧ (∀ a, a = i ∨ a = j) ∧
    SmallReducibleFiberShape E (p ⁻¹' {b}) C (fun a ↦ a.val) ty ∧
    (∀ i, f.fiberPrimitiveWeight b i = 1) ∧ D.componentMatrix f.dimension i j = 2) ∨
  (Nat.card C = 3 ∧ ∃ i j k : C, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    (∀ a, a = i ∨ a = j ∨ a = k) ∧
    SmallReducibleFiberShape E (p ⁻¹' {b}) C (fun a ↦ a.val) ty ∧
    (∀ i, f.fiberPrimitiveWeight b i = 1) ∧ D.componentMatrix f.dimension i j = 1 ∧
    D.componentMatrix f.dimension i k = 1 ∧ D.componentMatrix f.dimension j k = 1) ∨
  (4 ≤ Nat.card C ∧ ∃ kind : IntersectionMatrix.LargeGraphKind,
    kind.toKodairaFiberType = ty ∧ IntersectionMatrix.LargeGraphShape G (f.fiberPrimitiveWeight b) kind ∧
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
/-- For a fiber over a Hausdorff curve, two described Kodaira geometries have the same type.
The model, total space, and base lie in `Type` as in the component classification. -/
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

/-- On a compact Hausdorff surface, a multiple fiber of a relatively minimal elliptic
fibration has a Kodaira type in the I series. -/
theorem fiberGeometry_multiple (hm : IsRelativelyMinimal E p)
    (hmult : 1 < f.fiberMultiplicity b) {ty : KodairaFiberType} (h : f.FiberGeometry b ty) :
    ∃ n, ty = .I n := by
  rcases h with ⟨_,hshape,_⟩ | ⟨_,_,_,_,_,hshape,_,_⟩ |
    ⟨_,_,_,_,_,_,_,_,hshape,_,_,_,_⟩ | ⟨_,kind,hkind,hshape,_⟩
  · exact f.multiple_irreducible_type b hm hmult hshape
  · exact f.multiple_small_type b hm hmult hshape
  · exact f.multiple_small_type b hm hmult hshape
  · obtain ⟨n,hn⟩ := f.multiple_large_type b hm hmult kind hshape
    exact ⟨n,hkind.symm.trans hn⟩

/-- On a compact Hausdorff surface, every fiber of a relatively minimal elliptic fibration has
one of the listed Kodaira geometries. -/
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

/-- Every fiber of a relatively minimal elliptic fibration on a compact Hausdorff surface has a
unique Kodaira type and positive multiplicity, with the stated component geometry and weights.
The model, total space, and base lie in `Type` as in the component classification. -/
theorem kodaira_fiber_classification (hm : IsRelativelyMinimal E p) :
    ∃! data : KodairaFiberType × ℕ,
      data.2 = f.fiberMultiplicity b ∧ 0 < data.2 ∧ f.FiberGeometry b data.1 ∧
      (∀ i, (f.isCompactFiberDivisor b).weight i = data.2 * f.fiberPrimitiveWeight b i) ∧
      (∀ i, 2 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) →
        (f.isCompactFiberDivisor b).componentMatrix f.dimension i i = -2 ∧ ((f.isCompactFiberDivisor b).component i).arithmeticGenus = 0 ∧
        ∃ j : RiemannSphere → X, IsEmbeddedRationalCurve E j ∧ range j = i.val) ∧
      (1 < data.2 → ∃ n, data.1 = .I n) := by
  classical
  let D := f.isCompactFiberDivisor b
  let := D.finite.fintype
  obtain ⟨ty,hty⟩ := f.fiberGeometry_exists b hm
  have hcomp (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) (hcard : 2 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) := by
    let : Nontrivial ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    exact f.component_of_reducible b hm i
  refine ⟨(ty, f.fiberMultiplicity b), ⟨rfl, f.fiberMultiplicity_pos b, hty,
    f.fiberWeight_eq_mul_primitiveWeight b, hcomp, ?_⟩, ?_⟩
  · exact fun hmult ↦ f.fiberGeometry_multiple b hm hmult hty
  · intro other ho
    apply Prod.ext
    · exact f.fiberGeometry_unique b ho.2.2.1 hty
    · exact ho.1

end ComplexGeometry.IsEllipticFibration

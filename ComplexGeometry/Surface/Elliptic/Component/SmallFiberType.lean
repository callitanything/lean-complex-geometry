module

public import ComplexGeometry.Surface.Elliptic.Component.SmallSingular
public import ComplexGeometry.Surface.Elliptic.Component.SmallWeights
public import ComplexGeometry.Surface.Elliptic.Component.IrreducibleFiberType
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
public import ComplexGeometry.Surface.Fibration.Intersection.ComponentMatrix
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Elliptic.Component.NormalForm
import ComplexGeometry.Surface.Elliptic.Component.PairIntersection

/-! # Types of elliptic fibers with at most three components -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open LineCocycle Module

/-- Local models and incidence data for fibers with two or three components. -/
inductive SmallReducibleFiberShape (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] (S : Set X)
    (C : Type) (component : C → Set X) : KodairaFiberType → Prop
  | twoNodes (i j : C) (x y : X) : i ≠ j → (∀ k, k = i ∨ k = j) →
      Nat.card C = 2 → (S \ hypersurfaceRegularLocus E S).ncard = 2 → x ≠ y →
      component i ∩ component j = {x,y} →
      S \ hypersurfaceRegularLocus E S = {x,y} →
      IsOrdinaryDoublePointAt E S x → IsOrdinaryDoublePointAt E S y →
      SmallReducibleFiberShape E S C component (.I 2)
  | twoTangent (i j : C) (x : X) (q : X → ℂ × ℂ) :
      i ≠ j → (∀ k, k = i ∨ k = j) →
      Nat.card C = 2 → (S \ hypersurfaceRegularLocus E S).ncard = 1 →
      component i ∩ component j = {x} → S \ hypersurfaceRegularLocus E S = {x} →
      IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x → q x = 0 →
      (∀ᶠ y in 𝓝 x, y ∈ S ↔ (q y).2 = 0 ∨ (q y).2 = (q y).1 ^ 2) →
      SmallReducibleFiberShape E S C component .III
  | threeNodes (i j k : C) (x y z : X) :
      i ≠ j → i ≠ k → j ≠ k → (∀ a, a = i ∨ a = j ∨ a = k) →
      Nat.card C = 3 → (S \ hypersurfaceRegularLocus E S).ncard = 3 →
      x ≠ y → x ≠ z → y ≠ z →
      component i ∩ component j = {x} → component i ∩ component k = {y} →
      component j ∩ component k = {z} → S \ hypersurfaceRegularLocus E S = {x,y,z} →
      IsOrdinaryDoublePointAt E S x → IsOrdinaryDoublePointAt E S y → IsOrdinaryDoublePointAt E S z →
      SmallReducibleFiberShape E S C component (.I 3)
  | threeLines (i j k : C) (x : X) (q : X → ℂ × ℂ) :
      i ≠ j → i ≠ k → j ≠ k → (∀ a, a = i ∨ a = j ∨ a = k) →
      Nat.card C = 3 → (S \ hypersurfaceRegularLocus E S).ncard = 1 →
      component i ∩ component j = {x} → component i ∩ component k = {x} →
      component j ∩ component k = {x} → S \ hypersurfaceRegularLocus E S = {x} →
      IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x → q x = 0 →
      (∀ᶠ y in 𝓝 x, y ∈ S ↔ (q y).1 = 0 ∨ (q y).2 = 0 ∨ (q y).2 = (q y).1) →
      SmallReducibleFiberShape E S C component .IV

/-- The type is determined by the numbers of components and singular points. -/
theorem smallReducibleFiberShape_unique {E X C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {S : Set X} {component : C → Set X}
    {a b : KodairaFiberType} (ha : SmallReducibleFiberShape E S C component a)
    (hb : SmallReducibleFiberShape E S C component b) : a = b := by
  cases ha <;> cases hb
  all_goals try rfl
  all_goals exfalso
  all_goals omega

namespace IsEllipticFibration

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)

/-- The one-component classification together with its positive common weight. -/
theorem sole_component_unique_type_and_weights
    [Subsingleton ↥(divisorComponents (fiberDivisorSection f.holomorphic b))] :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    (0 < D.multiplicity ∧ ∀ i, D.primitiveWeight i = 1 ∧ D.weight i = D.multiplicity) ∧
      ∃! ty : KodairaFiberType, IrreducibleFiberShape E (p ⁻¹' {b}) ty := by
  exact ⟨f.sole_component_weights b, f.sole_component_unique_type b⟩

/-- A two-component fiber has a unique type, with all weights and components. -/
theorem two_components_unique_type (hm : IsRelativelyMinimal E p)
    (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) (hij : i ≠ j)
    (hcover : ∀ a, a = i ∨ a = j) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    ∃! ty : KodairaFiberType,
      SmallReducibleFiberShape E (p ⁻¹' {b}) ↥(divisorComponents (fiberDivisorSection f.holomorphic b))
        (fun a ↦ a.val) ty ∧ 0 < D.multiplicity ∧
      (∀ a, D.primitiveWeight a = 1 ∧ D.weight a = D.multiplicity) ∧
      (∀ a, D.componentMatrix f.dimension a a = -2 ∧ (D.component a).arithmeticGenus = 0 ∧
        ∃ j : RiemannSphere → X, IsEmbeddedRationalCurve E j ∧ range j = a.val) ∧
      D.componentMatrix f.dimension i j = 2 := by
  classical
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let : Nontrivial ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := ⟨⟨i,j,hij⟩⟩
  have hw := f.two_components_weights b hm i j hij hcover
  have hcomp := f.two_components_card b i j hij hcover
  have hsing := f.two_components_singular_set b hm i j hij hcover
  have hgeom : ∃ ty, SmallReducibleFiberShape E (p ⁻¹' {b})
      ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) (fun a ↦ a.val) ty := by
    rcases f.two_components_normal_form_or_nodes b hm i j hij hcover with
      ⟨x,q,hset,hq,hq0,hform⟩ | ⟨x,y,hxy,hset,hx,hy⟩
    · have hsing' : (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) = {x} := hsing.trans hset
      have hn : ((p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b})).ncard = 1 := by rw [hsing']; simp
      exact ⟨.III,.twoTangent i j x q hij hcover hcomp hn hset hsing' hq hq0 hform⟩
    · have hsing' : (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) = {x,y} := hsing.trans hset
      have hn : ((p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b})).ncard = 2 := by
        rw [hsing']; exact Set.ncard_pair hxy
      exact ⟨.I 2,.twoNodes i j x y hij hcover hcomp hn hxy hset hsing' hx hy⟩
  obtain ⟨ty,hty⟩ := hgeom
  have hrat (a : _) := f.component_of_reducible b hm a
  refine ⟨ty,⟨hty,hw.1,hw.2,hrat,f.two_components_intersection_eq_two b hm i j hij hcover⟩,?_⟩
  intro other ho
  exact smallReducibleFiberShape_unique ho.1 hty

/-- A three-component fiber has a unique type, with all weights and components. -/
theorem three_components_unique_type (hm : IsRelativelyMinimal E p)
    (i j k : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcover : ∀ a, a = i ∨ a = j ∨ a = k) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    ∃! ty : KodairaFiberType,
      SmallReducibleFiberShape E (p ⁻¹' {b}) ↥(divisorComponents (fiberDivisorSection f.holomorphic b))
        (fun a ↦ a.val) ty ∧ 0 < D.multiplicity ∧
      (∀ a, D.primitiveWeight a = 1 ∧ D.weight a = D.multiplicity) ∧
      (∀ a, D.componentMatrix f.dimension a a = -2 ∧ (D.component a).arithmeticGenus = 0 ∧
        ∃ j : RiemannSphere → X, IsEmbeddedRationalCurve E j ∧ range j = a.val) ∧
      D.componentMatrix f.dimension i j = 1 ∧ D.componentMatrix f.dimension i k = 1 ∧
      D.componentMatrix f.dimension j k = 1 := by
  classical
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let : Nontrivial ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) := ⟨⟨i,j,hij⟩⟩
  have hw := f.three_components_weights b hm i j k hij hik hjk hcover
  have hcomp := f.three_components_card b i j k hij hik hjk hcover
  have hsing := f.three_components_singular_set b hm i j k hij hik hjk hcover
  have hgeom : ∃ ty, SmallReducibleFiberShape E (p ⁻¹' {b})
      ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) (fun a ↦ a.val) ty := by
    rcases f.three_components_normal_form_or_nodes b hm i j k hij hik hjk hcover with
      ⟨x,q,hijx,hikx,hjkx,hq,hq0,hform⟩ |
      ⟨x,y,z,hxy,hxz,hyz,hijx,hiky,hjkz,hx,hy,hz⟩
    · have hsing' : (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) = {x} := by
        rw [hsing,hijx,hikx,hjkx]
        simp
      have hn : ((p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b})).ncard = 1 := by rw [hsing']; simp
      exact ⟨.IV,.threeLines i j k x q hij hik hjk hcover hcomp hn hijx hikx hjkx hsing' hq hq0 hform⟩
    · have hsing' : (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) = {x,y,z} := by
        rw [hsing,hijx,hiky,hjkz]
        ext w
        simp only [mem_union,mem_insert_iff,mem_singleton_iff]
        tauto
      have hn : ((p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b})).ncard = 3 := by
        rw [hsing',Set.ncard_insert_of_notMem (by simp [hxy,hxz]),Set.ncard_pair hyz]
      exact ⟨.I 3,.threeNodes i j k x y z hij hik hjk hcover hcomp hn hxy hxz hyz
        hijx hiky hjkz hsing' hx hy hz⟩
  obtain ⟨ty,hty⟩ := hgeom
  have hrat (a : _) := f.component_of_reducible b hm a
  refine ⟨ty,⟨hty,hw.1,hw.2,hrat,(f.three_components_form_triangle b hm i j k hij hik hjk hcover).2⟩,?_⟩
  intro other ho
  exact smallReducibleFiberShape_unique ho.1 hty

end IsEllipticFibration

end ComplexGeometry

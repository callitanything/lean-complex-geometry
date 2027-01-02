module

public import ComplexGeometry.Divisor.Factorization.FactorCover
import ComplexGeometry.Divisor.Equation.LocalPresentation
public import ComplexGeometry.LineBundle.Section.ScalarSection
public import ComplexGeometry.Divisor.Weight.WeightedTensor
import ComplexGeometry.AnalyticSet.Equation.MarkedPair

/-!
# Two sections expressed by the same finite family of lines

Read the first coordinate of each weight for the scalar function
and the second for the given line bundle section.
-/

public section

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.FactorCover

variable {E M ι I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  {T : M → ℂ} {s : L.sections} {U : Opens M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [Fintype I] (C : FactorCover T s U I)

theorem product_eq (b : ℕ × ℕ → ℕ) {x : U} {i : I} (hi : x.val ∈ (C.patch i).domain) :
    (fun y ↦ ∏ w : C.weights, (C.line w).coeff (C.component w).val i y ^ b w.val)
      =ᶠ[𝓝 x] (fun y ↦ ∏ w : C.weights, (C.patch i).equation w.val y.val ^ b w.val) := by
  filter_upwards [(continuous_subtypeVal : Continuous (Subtype.val : U → M)).continuousAt
    |>.eventually ((C.patch i).domain.isOpen.mem_nhds hi)] with y hy
  apply Finset.prod_congr rfl
  intro w hw
  rw [C.coeff_component w hy]

theorem presents_scalar (t : HolomorphicFunction E U) (ht : ∀ x : U, t x = T x.val) :
    Presents C.line C.component (fun w ↦ w.val.1) (scalarSection t) := by
  apply presents_of_local (L := C.line) (s := C.component) (A := trivial E U)
    (u := scalarSection t) (m := fun w ↦ w.val.1)
    (fun w ↦ (C.divisor w.val).dense_ne_zero)
  intro x
  let i := C.indexAt x
  have hi : x.val ∈ (C.patch i).domain := C.mem_domain x
  have hw : ∀ j, ((C.patch i).m j, (C.patch i).a j) ∈ C.weights := by
    intro j
    exact C.mem_weights.mpr ⟨i, j, rfl⟩
  have hp := (((C.patch i).pair x.val hi).associated_products hw).1
  have hp' := hp.comp (contMDiff_subtypeVal x) rfl
  refine ⟨fun _ ↦ i, (trivial E U).indexAt x, fun _ ↦ hi,
    (trivial E U).mem_domain x, ?_⟩
  have he := LocallyAssociatedAt.of_eventuallyEq (E := E) (C.product_eq Prod.fst hi)
  apply he.trans
  have ht' : (trivial E U).coeff (scalarSection t).val ((trivial E U).indexAt x) =
      (fun y : U ↦ T y.val) := by
    funext y
    simpa [LineCocycle.coeff, trivial, scalarSection] using ht y
  rw [ht']
  simpa only [FactorPatch.equation, Function.comp_def] using hp'

theorem presents_section :
    Presents C.line C.component (fun w ↦ w.val.2) (L.toOpen U s) := by
  apply presents_of_local (L := C.line) (s := C.component) (A := L.restrict U)
    (u := L.toOpen U s) (m := fun w ↦ w.val.2)
    (fun w ↦ (C.divisor w.val).dense_ne_zero)
  intro x
  let i := C.indexAt x
  have hi : x.val ∈ (C.patch i).domain := C.mem_domain x
  have hw : ∀ j, ((C.patch i).m j, (C.patch i).a j) ∈ C.weights := by
    intro j
    exact C.mem_weights.mpr ⟨i, j, rfl⟩
  have hp := (((C.patch i).pair x.val hi).associated_products hw).2
  have hp' := hp.comp (contMDiff_subtypeVal x) rfl
  refine ⟨fun _ ↦ i, (C.patch i).frame, fun _ ↦ hi,
    (C.patch i).subset hi, ?_⟩
  have he := LocallyAssociatedAt.of_eventuallyEq (E := E) (C.product_eq Prod.snd hi)
  apply he.trans
  change LocallyAssociatedAt E
    (fun y : U ↦ ∏ w : C.weights, (C.patch i).equation w.val y.val ^ w.val.2)
    (fun y : U ↦ L.coeff s.val (C.patch i).frame y.val) x
  simpa only [FactorPatch.equation, Function.comp_def] using hp'

end ComplexGeometry.LineCocycle.FactorCover

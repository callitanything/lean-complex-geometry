module

public import ComplexGeometry.Surface.Inoue.Family.Pullback
import ComplexGeometry.Topology.Homotopy.SimplyConnectedProduct
public import ComplexGeometry.Surface.Inoue.Family.FamilyFiber
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import ComplexGeometry.Topology.Covering.Deck.CoverTower

/-!
# Universal covers and embedded fibers after base change
-/

public section

open Function Set Filter
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.InouePlus

variable (P : InouePlus) {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] {f : B → ℂ}
  (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ f) [T2Space B] [LocallyCompactSpace B]

theorem universal_cover [SimplyConnectedSpace B] :
    SimplyConnectedSpace (InouePlane × B) ∧ IsCoveringMap (P.coverMap hf) ∧
      Nonempty (deck (P.coverMap hf) ≃* P.d.extension.group) ∧
      ∀ x, Nonempty (FundamentalGroup (P.Pullback hf) x ≃* P.d.extension.group) := by
  let := simplyConnectedSpace_prod InouePlane B
  let e := (P.changeEquiv hf).trans P.reference
  refine ⟨inferInstance, (P.pullback_quotient hf).isCoveringMap,
    ⟨(orbitDeckEquiv (P.ChangeGroup hf)).symm.trans e⟩, ?_⟩
  intro x
  obtain ⟨i⟩ := nonempty_fundamentalGroup_equiv_of_quotient (P.pullback_quotient hf) x
  exact ⟨i.trans e⟩

theorem deck_action [ConnectedSpace B] (g : deck (P.coverMap hf)) :
    ∃ a : P.d.extension.group, ∀ z : InouePlane × B, (g.val z).2 = z.2 ∧
      (g.val z).1.val.1 = a.val.a * z.1.val.1 + a.val.b := by
  obtain ⟨l, rfl⟩ := (orbitDeckEquiv (P.ChangeGroup hf) (X := InouePlane × B)).surjective g
  exact ⟨P.reference (P.changeEquiv hf l), fun z ↦ ⟨rfl, P.change_first hf l z⟩⟩

variable [IsManifold 𝓘(ℂ, ℂ) ∞ B]

theorem exists_fiber (b : B) :
    ∃ i : (P.atParam (f b)).Surface → P.Pullback hf,
      P.toFamily hf ∘ i = P.inclusion (f b) ∧
      Topology.IsClosedEmbedding i ∧ ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, (ℂ × ℂ) × ℂ) ∞ i ∧
      range i = P.toBase hf ⁻¹' {b} ∧
      ∀ x, ∃ r : P.Pullback hf → (P.atParam (f b)).Surface,
        ContMDiffAt 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ r (i x) ∧ r ∘ i =ᶠ[𝓝 x] id := by
  obtain ⟨i, ⟨hi, he, hk⟩, _⟩ := P.pullback_universal hf (P.inclusion_holomorphic (f b))
    (contMDiff_const (c := b)) (funext (P.parameter_inclusion (f b)))
  have hinj : Injective i := by
    apply Injective.of_comp (f := P.toFamily hf) (g := i)
    rw [he]
    exact P.inclusion_injective (f b)
  refine ⟨i, he, hi.continuous.isClosedEmbedding hinj, hi, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact congrFun hk x
    intro h
    have hz : P.toBase hf z = b := h
    have hu : P.toFamily hf z ∈ range (P.inclusion (f b)) := by
      rw [P.range_inclusion]
      exact (P.parameter_toFamily hf z).trans (congrArg f hz)
    obtain ⟨x, hx⟩ := hu
    exact ⟨x, P.pullback_ext hf ((congrFun he x).trans hx) ((congrFun hk x).trans hz.symm)⟩
  intro x
  obtain ⟨r, hr, hr'⟩ := P.local_retraction (f b) x
  refine ⟨r ∘ P.toFamily hf, ?_, ?_⟩
  · rw [← show P.toFamily hf (i x) = P.inclusion (f b) x from congrFun he x] at hr
    exact hr.comp _ ((P.toFamily_holomorphic hf) _)
  rw [Function.comp_assoc, he]
  exact hr'

end ComplexGeometry.InouePlus

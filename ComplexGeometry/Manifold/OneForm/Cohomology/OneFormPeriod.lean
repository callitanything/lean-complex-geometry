module

import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormConstants
public import ComplexGeometry.Topology.Period.Character.PeriodEvaluation
public import ComplexGeometry.Manifold.OneForm.Integral.RealOneForm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Integrating a closed real one-form along continuous loops

A primitive along a continuous map is locally the composition with a
smooth primitive on the manifold. Differences of its endpoint values
do not depend on any choices.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

namespace RealOneForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {α η : RealOneForm E M}
  {u v : M → ℝ}

/-- Continuation of primitives along a map. Additive constants can
be absorbed in the local primitive on the manifold. -/
def PrimitiveAlong (α : RealOneForm E M) {Z : Type*} [TopologicalSpace Z] (γ : Z → M)
    (U : Z → ℝ) : Prop :=
  ∀ z, ∃ u, α.HasPrimitiveAt u (γ z) ∧ ∀ᶠ t in 𝓝 z, U t = u (γ t)

/-- Evaluation on loops by the endpoint difference of a continued
primitive. This definition works before a homology character has been
constructed from a covering. -/
def IsPeriod (α : RealOneForm E M) (L : FirstHomology M →+ ℝ) : Prop :=
  ∀ x : M, ∀ γ : Path x x, ∃ U, α.PrimitiveAlong γ U ∧
    L (hurewicz x (.of (.mk γ))).toAdd = U 1 - U 0

variable {L K : FirstHomology M →+ ℝ}
  {Z : Type*} [TopologicalSpace Z] {γ : Z → M} {U V : Z → ℝ}

namespace PrimitiveAlong

theorem continuous (h : α.PrimitiveAlong γ U) (hc : Continuous γ) : Continuous U := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨u,hu,hu'⟩ := h z
  exact (hu.smooth.continuousAt.comp hc.continuousAt).congr_of_eventuallyEq hu'

theorem comp (h : α.PrimitiveAlong γ U) {T : Type*} [TopologicalSpace T]
    {f : T → Z} (hf : Continuous f) : α.PrimitiveAlong (γ ∘ f) (U ∘ f) := by
  intro t
  obtain ⟨u,hu,h'⟩ := h (f t)
  exact ⟨u,hu,hf.continuousAt.eventually h'⟩

theorem add (h : α.PrimitiveAlong γ U) (k : η.PrimitiveAlong γ V) :
    (α + η).PrimitiveAlong γ (U + V) := by
  intro z
  obtain ⟨u,hu,h'⟩ := h z
  obtain ⟨v,hv,k'⟩ := k z
  exact ⟨_,hu.add hv,(h'.and k').mono fun _ ht ↦ congrArg₂ (· + ·) ht.1 ht.2⟩

theorem smul (h : α.PrimitiveAlong γ U) (r : ℝ) :
    (r • α).PrimitiveAlong γ (r • U) := by
  intro z
  obtain ⟨u,hu,h'⟩ := h z
  exact ⟨_,hu.smul r,h'.mono fun _ ht ↦ congrArg (r • ·) ht⟩

theorem sub_eq [IsManifold 𝓘(ℝ,E) ∞ M] [PreconnectedSpace Z]
    (h : α.PrimitiveAlong γ U) (k : α.PrimitiveAlong γ V) (hc : Continuous γ) (x y : Z) :
    U x - U y = V x - V y := by
  have he : IsLocallyConstant (U - V) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    obtain ⟨u,hu,h'⟩ := h z
    obtain ⟨v,hv,k'⟩ := k z
    filter_upwards [h',k',hc.continuousAt.eventually (hu.sub_eventually_eq hv)] with t ht ht' ht''
    simp only [Pi.sub_apply,ht,ht',h'.self_of_nhds,k'.self_of_nhds]
    exact ht''
  have hh : U x - V x = U y - V y := he.apply_eq_of_preconnectedSpace x y
  linarith

end PrimitiveAlong

namespace IsPeriod

theorem of_cover {p : Z → M} {hp : IsCoveringMap p} (hs : Surjective p)
    (hu : α.PrimitiveAlong p U) (h : IsCoverPeriod hp U L) : α.IsPeriod L := by
  intro x γ
  obtain ⟨z,hz⟩ := hs x
  obtain ⟨Γ,he,_⟩ := hp.exists_path_lifts γ.toContinuousMap z (γ.source.trans hz.symm)
  have hΓ := hu.comp Γ.continuous
  rw [he] at hΓ
  exact ⟨_,hΓ,h.evaluate γ Γ he⟩

theorem add (h : α.IsPeriod L) (k : η.IsPeriod K) : (α + η).IsPeriod (L + K) := by
  intro x γ
  obtain ⟨U,hU,he⟩ := h x γ
  obtain ⟨V,hV,he'⟩ := k x γ
  refine ⟨_,hU.add hV,?_⟩
  rw [AddMonoidHom.add_apply,he,he',Pi.add_apply,Pi.add_apply]
  abel

theorem smul (h : α.IsPeriod L) (r : ℝ) : (r • α).IsPeriod (r • L) := by
  intro x γ
  obtain ⟨U,hU,he⟩ := h x γ
  refine ⟨_,hU.smul r,?_⟩
  rw [AddMonoidHom.smul_apply,he,smul_sub]
  rfl

theorem locallyExact (h : α.IsPeriod L) : α.LocallyExact := by
  intro x
  obtain ⟨_,h',_⟩ := h x (Path.refl x)
  obtain ⟨u,hu,_⟩ := h' 0
  exact ⟨u,hu⟩

theorem unique [IsManifold 𝓘(ℝ,E) ∞ M] [PathConnectedSpace M]
    (h : α.IsPeriod L) (k : α.IsPeriod K) : L = K := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  ext a
  obtain ⟨b,hb⟩ := (isAbelianization_hurewicz x).surjective (.ofAdd a)
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective b.toPath
  have hb' : FundamentalGroup.fromPath (.mk γ) = b := congrArg FundamentalGroup.fromPath hγ
  have ha : (hurewicz x (.of (.mk γ))).toAdd = a :=
    congrArg Multiplicative.toAdd ((congrArg (hurewicz x) hb').trans hb)
  obtain ⟨U,hU,h₁⟩ := h x γ
  obtain ⟨V,hV,h₂⟩ := k x γ
  rw [← ha,h₁,h₂]
  exact hU.sub_eq hV γ.continuous _ _

end IsPeriod

end RealOneForm

end ComplexGeometry

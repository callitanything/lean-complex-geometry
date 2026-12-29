module

public import ComplexGeometry.Topology.Cohomology.Cech.EdgePrimitive
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Local constancy from equality on edges
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial
open Filter TopologicalSpace
open scoped Topology

variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]

theorem isLocallyConstant_of_edges {A : Type*} {U : Opens X} (f : X → A)
    (hf : ∀ s : (singularSet X) _⦋1⦌, (∀ y, s.down.hom y ∈ U) →
      f (edgeEquiv X s 1) = f (edgeEquiv X s 0)) :
    IsLocallyConstant (fun x : U ↦ f x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hn : ∀ᶠ y in 𝓝 x.val, f y = f x.val := by
    filter_upwards [pathComponentIn_mem_nhds (U.isOpen.mem_nhds x.property)] with y hy
    obtain ⟨p,hp⟩ := hy
    let s := (edgeEquiv X).symm p.toContinuousMap
    have he : edgeEquiv X s = p.toContinuousMap := (edgeEquiv X).apply_symm_apply _
    have hm : ∀ z, s.down.hom z ∈ U := by
      rintro ⟨z⟩
      obtain ⟨t,rfl⟩ := Convexity.StdSimplex.homeomorphI.symm.surjective z
      change edgeEquiv X s t ∈ U
      rw [he]
      exact hp t
    have h := hf s hm
    rw [he] at h
    exact (congrArg f p.target).symm.trans (h.trans (congrArg f p.source))
  exact (continuous_subtypeVal.continuousAt (x := x)).tendsto.eventually hn

theorem IsEdgePrimitiveOn.isLocallyConstant_sub {A : Type} [AddCommGroup A]
    {U V W : Opens X} (hU : W ≤ U) (hV : W ≤ V) {a : Cochain (singularSet X) A 1}
    {g k : X → A} (hg : IsEdgePrimitiveOn U a g) (hk : IsEdgePrimitiveOn V a k) :
    IsLocallyConstant (fun x : W ↦ k x - g x) := by
  apply isLocallyConstant_of_edges (U := W) (fun x ↦ k x - g x)
  intro s hs
  have h₁ := hk s (fun t ↦ hV (hs t))
  have h₂ := hg s (fun t ↦ hU (hs t))
  rw [sub_eq_iff_eq_add.mp h₁, sub_eq_iff_eq_add.mp h₂]
  abel

end ComplexGeometry.Singular

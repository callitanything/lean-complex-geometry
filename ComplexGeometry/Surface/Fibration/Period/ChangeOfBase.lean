module

import ComplexGeometry.Surface.Fibration.Period.InvariantClass
public import ComplexGeometry.Topology.FiberBundle.Transport.FiberSquare
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeInvariants
public import ComplexGeometry.Topology.FiberBundle.Transport.FiberMotion

/-!
# Trivial action on first cohomology after change of base
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace RationalCohomology

namespace FiberSquare

variable {X B C F : Type} [TopologicalSpace X] [TopologicalSpace C] [TopologicalSpace F]
  {p : X → B} {q : C → B} {u : ℂ → B} {v : ℂ → C} {g : ℂ → ℂ}

/-- Pull a parametrization back to a new plane covering. -/
def motion [TopologicalSpace B] (T : FiberMotion p u F) (hv : Continuous v) (hg : Continuous g)
    (h : ∀ z, q (v z) = u (g z)) : FiberMotion (base p q) v F where
  toContinuousMap := ⟨fun t ↦ ⟨(v t.1,T.toContinuousMap (g t.1,t.2)),
    (h t.1).trans (T.projects _ _).symm⟩,
    ((hv.comp continuous_fst).prodMk
      (T.toContinuousMap.continuous.comp ((hg.comp continuous_fst).prodMk continuous_snd))).subtype_mk _⟩
  projects _ _ := rfl
  iso z := (fiberAt p (h z)).symm.isHomeomorph.comp (T.iso (g z))

theorem invariant_after_base_change [TopologicalSpace B] [T2Space X] [T2Space C]
    (T : FiberMotion p u F) (hv : IsCoveringMap v) (hg : Continuous g)
    (hg₀ : g 0 = 0) (h : ∀ z, q (v z) = u (g z))
    (hr : ∀ z, v z = v 0 → ∀ r : u (g z) = u 0, pullback (T.atReturn (g z) r) 1 =
      pullback (T.atReturn 0 rfl) 1)
    [CompactSpace ↥(base p q ⁻¹' {v 0})]
    (α : RationalCohomology ↥(base p q ⁻¹' {v 0}) 1) :
    α ∈ invariantFiberClasses (base p q) (⟨v 0,trivial⟩ : ↥(⊤ : Opens C)) 1 := by
  let S := motion T hv.continuous hg h
  have h₀ := (h 0).trans (congrArg u hg₀)
  let e := fiberAt p h₀
  apply S.mem_invariant_of_returns hv _ α
  intro z hz
  apply LinearMap.ext
  intro β
  obtain ⟨δ,rfl⟩ := (homeomorphPullback e 1).surjective β
  have r := (h z).symm.trans ((congrArg q hz).trans h₀)
  rw [homeomorphPullback_apply,pullback_comp_apply,pullback_comp_apply]
  change pullback (T.atReturn (g z) r) 1 δ = pullback (T.atReturn (g 0) (congrArg u hg₀)) 1 δ
  rw [hr z hz,hr 0 rfl]

end FiberSquare

end ComplexGeometry

module

public import ComplexGeometry.LineBundle.Modification.HartogsPullback
public import ComplexGeometry.LineBundle.Pullback.PullbackUnit
public import Oka.LocalImage

/-!
# The unit for a line bundle after modification in codimension two
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

variable {E F : Type*} {X Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace Y] [ChartedSpace F Y]
  {S : Set Y} {p : X → Y} {σ : Y → X}
  (hc : HasCodimTwoCharts F S) (hS : IsClosed S)
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  (hi : ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ σ Sᶜ)
  (hr : ∀ y ∈ Sᶜ, p (σ y) = y) (hd : Dense (σ '' Sᶜ))

namespace LineCocycle

variable {ι : Type*} (L : LineCocycle F Y ι)

theorem isIso_pullbackUnit_of_bijective (h : ∀ U : Opens Y, Bijective (L.pullbackOn hp U)) :
    IsIso (L.pullbackUnit hp) := by
  have hm : Mono (L.pullbackUnit hp) := by
    constructor
    intro Z a b he
    ext U y
    apply (h (unop U)).injective
    refine (L.pullbackUnit_app hp (U := unop U) (a.val.app U y)).symm.trans
      (Eq.trans ?_ (L.pullbackUnit_app hp (U := unop U) (b.val.app U y)))
    exact congrArg (fun g ↦ g.val.app U y) he
  have hE : Epi (L.pullbackUnit hp) := by
    apply Oka.Transfer.epi_of_lifts
    intro U t y hy
    obtain ⟨a,ha⟩ := (h U).surjective t
    refine ⟨U,le_rfl,hy,a,?_⟩
    rw [Oka.Transfer.rst_id]
    exact (L.pullbackUnit_app hp a).trans ha
  exact isIso_of_mono_of_epi _

include hc hS hi hr hd in
theorem isIso_pullbackUnit_of_codimTwo (hs : Surjective p) :
    IsIso (L.pullbackUnit hp) :=
  L.isIso_pullbackUnit_of_bijective hp
    (L.bijective_pullbackOn_of_codimTwo hc hS hp hi hr hd hs)

end LineCocycle

end ComplexGeometry

module

public import ComplexGeometry.Sheaf.Coherent.Grauert
import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import Oka.CechDirectImage

/-!
# Exactness on the rows of a pushed injective resolution
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
  {p : M → N} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

open Oka Oka.AnalyticSheaf Oka.Grauert Oka.Transfer Oka.Grauert.Resolution

variable (J : InjectiveResolution A)

theorem epi_pushforward_proj (n : ℕ) (h : IsZero (higherDirectImage hp A (n+1))) :
    Epi ((holomorphicPushforward hp).map (proj J n)) := by
  let σ := (holomorphicFunctionsMap hp).ringMap
  have hz : IsZero (Cech.H σ J (n+1)) := IsZero.of_iso h (Cech.iso σ J (n+1)).symm
  apply epi_of_lifts
  intro U t
  have he : action (Cech.π σ J (n+1)) U t = 0 := by
    rw [hz.eq_of_tgt (Cech.π σ J (n+1)) 0]
    rfl
  intro y hy
  obtain ⟨V,i,hv,a,ha⟩ := (Cech.quotient_zero σ _).mp he y hy
  exact ⟨V,i,hv,(upstairs σ _ V).symm a,ha⟩

theorem shortExact_pushforward_row (n : ℕ) (h : IsZero (higherDirectImage hp A (n+1))) :
    ((row J n).map (holomorphicPushforward hp)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ (epi_pushforward_proj hp J n h)
  · apply (exact_iff _).mpr
    intro U x hx z hz
    let D := fiberTube hp.continuous U
    obtain ⟨y,hy⟩ := Cech.inc_lift J n (U := D) x hx
    refine ⟨U,le_rfl,hz,y,?_⟩
    rw [rst_id]
    exact hy
  · constructor
    intro Z a b he
    ext U x
    apply Cech.inj (inc_mono J n) (fiberTube hp.continuous (unop U))
    exact congrArg (fun g ↦ g.val.app U x) he

end ComplexGeometry

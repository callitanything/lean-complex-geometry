module

public import ComplexGeometry.Sheaf.DirectImage.DirectImageResolution
public import ComplexGeometry.Topology.FibreBundle.LocalProduct.FibreTube

/-!
# A local exactness criterion allowing the base neighbourhood to shrink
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

/-- A closed section over a tube becomes a boundary over a smaller tube.
The smaller open may depend on the section as well as the point. -/
def LocallyExactOnTubes (n : ℕ) : Prop :=
  ∀ (U : Opens N) (x : Sec (term J (n+1)) (fibreTube hp.continuous U)),
    action (d J (n+1)) _ x = 0 → ∀ z ∈ U,
      ∃ (V : Opens N) (i : V ≤ U), z ∈ V ∧
        ∃ y : Sec (term J n) (fibreTube hp.continuous V),
          action (d J n) _ y = rst _ (show fibreTube hp.continuous V ≤
            fibreTube hp.continuous U from fun _ h ↦ i h) x

theorem isZero_higherDirectImage_iff (n : ℕ) :
    IsZero (higherDirectImage hp A (n+1)) ↔ LocallyExactOnTubes hp J n := by
  let σ := (holomorphicFunctionsMap hp).ringMap
  constructor
  · intro hz U x hx z hzu
    obtain ⟨t,ht⟩ := Cech.inc_of_cycle J (n+1) x hx
    have h0 : IsZero (Cech.H σ J (n+1)) := IsZero.of_iso hz (Cech.iso σ J (n+1)).symm
    have hπ : action (Cech.π σ J (n+1)) U t = 0 := by
      rw [h0.eq_of_tgt (Cech.π σ J (n+1)) 0]
      rfl
    obtain ⟨V,i,hv,a,ha⟩ := (Cech.quotient_zero σ _).mp hπ z hzu
    let y : Sec (term J n) (fibreTube hp.continuous V) := a
    refine ⟨V,i,hv,y,?_⟩
    let j : fibreTube hp.continuous V ≤ fibreTube hp.continuous U := fun _ h ↦ i h
    have hy : action (proj J n) (fibreTube hp.continuous V) y = rst _ j t := ha
    rw [← proj_inc,← action_comp,hy,action_res,ht]
  · intro h
    apply IsZero.of_iso _ (Cech.iso σ J (n+1))
    have he : Epi (Cech.π σ J (n+1)) :=
      epi_of_lifts _ (fun _ s ↦ Cech.lift_class σ J (n+1) s)
    rw [IsZero.iff_id_eq_zero,← cancel_epi (Cech.π σ J (n+1)),Category.comp_id,comp_zero]
    ext U t
    apply (Cech.quotient_zero σ (D := unop U) t).mpr
    intro z hzu
    let b : Sec (syz J (n+1)) (fibreTube hp.continuous (unop U)) := upstairs σ _ (unop U) t
    obtain ⟨V,i,hv,y,hy⟩ := h (unop U) (action (inc J (n+1)) _ b)
      (action_null (inc_d J (n+1)) b) z hzu
    refine ⟨V,i,hv,y,?_⟩
    let j : fibreTube hp.continuous V ≤ fibreTube hp.continuous (unop U) := fun _ h ↦ i h
    change action (proj J n) (fibreTube hp.continuous V) y = rst _ j b
    apply Cech.inj (inc_mono J (n+1)) _
    rw [action_comp,proj_inc,hy,action_res]

end ComplexGeometry

module

public import ComplexGeometry.Sheaf.Module.Gluing.OpenEquivOn

/-!
# Gluing the images of sections under compatible local isomorphisms
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace OpenImage

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {L M N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V W : Opens X} {x : X}

open HolomorphicModule

variable {ι : Type*} (D : ι → Opens X) (hd : ∀ x : X, ∃ i, x ∈ D i)
  (e : ∀ i, Oka.Stein.Open.restrict (D i) L ≅ Oka.Stein.Open.restrict (D i) M)
  (he : ∀ (i j : ι) ⦃T : Opens X⦄ (hi : T ≤ D i) (hj : T ≤ D j) (s : onOpen L T),
    equivOn (e i) hi s = equivOn (e j) hj s)

include hd in
theorem cover_inf (V : Opens X) : V ≤ ⨆ i, V ⊓ D i := by
  intro x hx
  obtain ⟨i,hi⟩ := hd x
  exact Opens.mem_iSup.mpr ⟨i,hx,hi⟩

include hd he in
theorem exists_image_of_cover (s : onOpen L U) :
    ∃ t : onOpen M U, ∀ (i : ι) ⦃V : Opens X⦄ (j : V ≤ U) (k : V ≤ D i),
      HolomorphicModule.restrict M j t = equivOn (e i) k (HolomorphicModule.restrict L j s) := by
  let T (i : ι) := U ⊓ D i
  let t (i : ι) : onOpen M (T i) :=
    equivOn (e i) inf_le_right (HolomorphicModule.restrict L inf_le_left s)
  have h (i j : ι) :
      HolomorphicModule.restrict M (inf_le_left : T i ⊓ T j ≤ T i) (t i) =
      HolomorphicModule.restrict M (inf_le_right : T i ⊓ T j ≤ T j) (t j) := by
    simp only [t,equivOn_res,restrict_restrict]
    apply he
  obtain ⟨u,hu,_⟩ := existsUnique_gluing M T (fun _ ↦ inf_le_left) (cover_inf D hd U) t h
  refine ⟨u,?_⟩
  intro i V j k
  have hV : V ≤ T i := le_inf j k
  have hh := congrArg (HolomorphicModule.restrict M hV) (hu i)
  simpa only [t,equivOn_res,restrict_restrict] using hh

def gluedValue (s : onOpen L U) : onOpen M U :=
  (exists_image_of_cover D hd e he s).choose

theorem restrict_gluedValue (i : ι) (j : V ≤ U) (k : V ≤ D i) (s : onOpen L U) :
    HolomorphicModule.restrict M j (gluedValue D hd e he s) =
      equivOn (e i) k (HolomorphicModule.restrict L j s) :=
  (exists_image_of_cover D hd e he s).choose_spec i j k

end OpenImage

end ComplexGeometry

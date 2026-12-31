module

public import Mathlib.Topology.Order
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Replacing a point by its space of directions

A point off the center has a prescribed direction. Over the center every
direction occurs. The topology records the direction only above the chosen
coordinate domain, so no condition is imposed at the boundary of that domain.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace Topology

namespace ComplexGeometry

/-- A graph over the complement of a point, completed by a full fiber. -/
@[ext] structure PointReplacement {X Y : Type*} (a : X) (U : Set X) (d : X → Y) where
  base : X
  direction : Y
  outside : base ≠ a → direction = d base

namespace PointReplacement

variable {X Y : Type*} {a : X} {U : Set X} {d : X → Y}

def lift (x : X) : PointReplacement a U d := ⟨x, d x, fun _ ↦ rfl⟩

def exceptional (y : Y) : PointReplacement a U d := ⟨a,y,fun h ↦ (h rfl).elim⟩

@[simp] theorem base_lift (x : X) : (lift (a := a) (U := U) (d := d) x).base = x := rfl

@[simp] theorem direction_lift (x : X) :
    (lift (a := a) (U := U) (d := d) x).direction = d x := rfl

@[simp] theorem base_exceptional (y : Y) : (exceptional (a := a) (U := U) (d := d) y).base = a :=
  rfl

@[simp] theorem direction_exceptional (y : Y) :
    (exceptional (a := a) (U := U) (d := d) y).direction = y := rfl

theorem lift_base {p : PointReplacement a U d} (hp : p.base ≠ a) : lift p.base = p :=
  PointReplacement.ext rfl (p.outside hp).symm

theorem exceptional_direction {p : PointReplacement a U d} (hp : p.base = a) :
    exceptional p.direction = p :=
  PointReplacement.ext hp.symm rfl

theorem surjective_base : Surjective (base : PointReplacement a U d → X) :=
  fun x ↦ ⟨lift x,rfl⟩

theorem injective_exceptional : Injective (exceptional : Y → PointReplacement a U d) :=
  LeftInverse.injective (g := direction) fun _ ↦ rfl

theorem range_exceptional :
    range (exceptional : Y → PointReplacement a U d) = base ⁻¹' {a} := by
  ext p
  exact ⟨by rintro ⟨y,rfl⟩; exact rfl, fun h ↦ ⟨_, exceptional_direction h⟩⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

instance : TopologicalSpace (PointReplacement a U d) :=
  generateFrom {s | (∃ V, IsOpen V ∧ s = base ⁻¹' V) ∨
    (∃ W, IsOpen W ∧ s = base ⁻¹' U ∩ direction ⁻¹' W)}

theorem continuous_base : Continuous (base : PointReplacement a U d → X) :=
  continuous_def.mpr fun V hv ↦ isOpen_generateFrom_of_mem (Or.inl ⟨V,hv,rfl⟩)

theorem continuousAt_direction {p : PointReplacement a U d} (hp : p.base ∈ U) :
    ContinuousAt direction p := by
  rw [ContinuousAt, tendsto_def]
  intro W hW
  obtain ⟨V,hV,hVo,hpV⟩ := mem_nhds_iff.mp hW
  have ho : IsOpen ((base : PointReplacement a U d → X) ⁻¹' U ∩ direction ⁻¹' V) :=
    isOpen_generateFrom_of_mem (Or.inr ⟨V,hVo,rfl⟩)
  exact mem_of_superset (ho.mem_nhds ⟨hp,hpV⟩) fun _ h ↦ hV h.2

theorem tendsto_of_base {Z : Type*} {f : Z → PointReplacement a U d} {l : Filter Z}
    (hU : IsOpen U) {p : PointReplacement a U d}
    (hb : Tendsto (base ∘ f) l (𝓝 p.base))
    (hd : p.base ∈ U → Tendsto (direction ∘ f) l (𝓝 p.direction)) :
    Tendsto f l (𝓝 p) := by
  apply tendsto_nhds_generateFrom_iff.mpr
  rintro _ (⟨V,hV,rfl⟩ | ⟨W,hW,rfl⟩) hp
  · exact hb (hV.mem_nhds hp)
  · rw [preimage_inter]
    exact inter_mem (hb (hU.mem_nhds hp.1)) (hd hp.1 (hW.mem_nhds hp.2))

theorem continuousAt_of_base {Z : Type*} [TopologicalSpace Z] {f : Z → PointReplacement a U d}
    (hU : IsOpen U) {z : Z} (hb : ContinuousAt (base ∘ f) z)
    (hd : (f z).base ∈ U → ContinuousAt (direction ∘ f) z) :
    ContinuousAt f z :=
  tendsto_of_base hU hb hd

theorem continuousAt_lift (hU : IsOpen U) {x : X} (hd : x ∈ U → ContinuousAt d x) :
    ContinuousAt (lift : X → PointReplacement a U d) x :=
  continuousAt_of_base hU continuousAt_id hd

theorem continuous_exceptional (hU : IsOpen U) :
    Continuous (exceptional : Y → PointReplacement a U d) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    continuousAt_of_base hU continuousAt_const (fun _ ↦ continuousAt_id)

theorem t2Space [T2Space X] [T2Space Y] (ha : a ∈ U) : T2Space (PointReplacement a U d) := by
  apply t2Space_iff_nhds.mpr
  intro p q hpq
  by_cases he : p.base = q.base
  · have hp : p.base = a := by
      by_contra hn
      exact hpq ((lift_base hn).symm.trans ((congrArg lift he).trans
        (lift_base (he ▸ hn))))
    have hn : p.direction ≠ q.direction := fun h ↦ hpq (PointReplacement.ext he h)
    obtain ⟨V,W,hV,hW,hd⟩ := t2_separation_nhds hn
    exact ⟨_,continuousAt_direction (show p.base ∈ U by rw [hp]; exact ha) hV,
      _,continuousAt_direction (show q.base ∈ U by rw [← he,hp]; exact ha) hW,
      hd.preimage direction⟩
  · obtain ⟨V,W,hV,hW,hd⟩ := t2_separation_nhds he
    exact ⟨_,continuous_base.continuousAt hV,_,continuous_base.continuousAt hW,hd.preimage base⟩

variable (hU : IsOpen U) (hd : ∀ x ∈ U, x ≠ a → ContinuousAt d x)

include hU hd

theorem isProperMap_base [T1Space X] [CompactSpace Y] :
    IsProperMap (base : PointReplacement a U d → X) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨continuous_base, ?_⟩
  intro F x hx
  by_cases h : x = a
  · subst x
    let G := F.map direction
    refine ⟨exceptional G.lim,rfl,?_⟩
    rw [← tendsto_id']
    exact tendsto_of_base hU hx fun _ ↦ G.le_nhds_lim
  · refine ⟨lift x,rfl,?_⟩
    have hl : ContinuousAt (lift : X → PointReplacement a U d) x :=
      continuousAt_lift hU fun hu ↦ hd x hu h
    have ht := hl.tendsto.comp hx
    rw [← tendsto_id']
    exact ht.congr' ((hx.eventually (isOpen_compl_singleton.mem_nhds h)).mono
      fun p hp ↦ lift_base hp)

end PointReplacement

end ComplexGeometry

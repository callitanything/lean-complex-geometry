module

public import ComplexGeometry.Manifold.Germ.HolomorphicGerms
import ComplexGeometry.Manifold.Germ.AnalyticChart
public import ComplexGeometry.Manifold.Function.Basic

/-!
# Germs of holomorphic scalars on open neighborhoods
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}

namespace holomorphicGerms

/-- Extend by zero to represent a germ. Only the restriction to the given
open set is used in evaluating the germ. -/
def extend (f : HolomorphicFunction E U) (y : M) : ℂ :=
  if hy : y ∈ U then f ⟨y,hy⟩ else 0

theorem extend_apply (f : HolomorphicFunction E U) (hy : x ∈ U) :
    extend f x = f ⟨x,hy⟩ := dite_eq_left hy

theorem contMDiffAt_extend (f : HolomorphicFunction E U) (hx : x ∈ U) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (extend f) x := by
  have he : (fun y : U ↦ extend f y.val) = f := funext fun y ↦ extend_apply f y.property
  apply contMDiffAt_subtype_iff (x := (⟨x,hx⟩ : U)) |>.mp
  rw [he]
  exact f.contMDiff _

variable (E) in
/-- Take the germ at the given point, as a ring homomorphism. -/
def ofOpen (hx : x ∈ U) : HolomorphicFunction E U →+* holomorphicGerms E x where
  toFun f := ofFun (contMDiffAt_extend f hx)
  map_one' := by
    apply (ofFun_eq_iff _ (contMDiffAt_const (c := (1 : ℂ)))).mpr
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    exact extend_apply _ hy
  map_zero' := by
    apply (ofFun_eq_iff _ (contMDiffAt_const (c := (0 : ℂ)))).mpr
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    exact extend_apply _ hy
  map_mul' f g := by
    apply (ofFun_eq_iff _ ((contMDiffAt_extend f hx).mul (contMDiffAt_extend g hx))).mpr
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    rw [extend_apply _ hy,Pi.mul_apply,extend_apply _ hy,extend_apply _ hy]
    rfl
  map_add' f g := by
    apply (ofFun_eq_iff _ ((contMDiffAt_extend f hx).add (contMDiffAt_extend g hx))).mpr
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    rw [extend_apply _ hy,Pi.add_apply,extend_apply _ hy,extend_apply _ hy]
    rfl

@[simp] theorem value_ofOpen (hx : x ∈ U) (f : HolomorphicFunction E U) :
    value (ofOpen E hx f) = f ⟨x,hx⟩ := extend_apply f hx

theorem ofOpen_restrict (i : V ≤ U) (hx : x ∈ V) (f : HolomorphicFunction E U) :
    ofOpen E hx (holomorphicRestrict i f) = ofOpen E (i hx) f := by
  apply (ofFun_eq_iff (contMDiffAt_extend _ hx) (contMDiffAt_extend _ (i hx))).mpr
  filter_upwards [V.isOpen.mem_nhds hx] with y hy
  exact (extend_apply _ hy).trans (extend_apply f (i hy)).symm

theorem ofOpen_eq {hx : x ∈ U} {hy : x ∈ V}
    {f : HolomorphicFunction E U} {g : HolomorphicFunction E V}
    (he : ofOpen E hx f = ofOpen E hy g) :
    ∃ (W : Opens M) (_ : x ∈ W) (i : W ≤ U) (j : W ≤ V),
      holomorphicRestrict i f = holomorphicRestrict j g := by
  obtain ⟨D,hD,ho,hd⟩ := mem_nhds_iff.mp ((ofFun_eq_iff
    (contMDiffAt_extend f hx) (contMDiffAt_extend g hy)).mp he)
  let W : Opens M := U ⊓ V ⊓ ⟨D,ho⟩
  refine ⟨W,⟨⟨hx,hy⟩,hd⟩,fun _ h ↦ h.1.1,fun _ h ↦ h.1.2,ContMDiffMap.ext ?_⟩
  intro z
  exact (extend_apply f z.property.1.1).symm.trans
    ((hD z.property.2).trans (extend_apply g z.property.1.2))

theorem exists_ofOpen [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
    (u : holomorphicGerms E x) (hx : x ∈ U) :
    ∃ (W : Opens M) (_ : W ≤ U) (h : x ∈ W) (f : HolomorphicFunction E W),
      ofOpen E h f = u := by
  obtain ⟨g,hg,rfl⟩ := exists_rep u
  obtain ⟨D,hD,ho,hd⟩ := mem_nhds_iff.mp (eventually_contMDiffAt_scalar hg)
  let W : Opens M := U ⊓ ⟨D,ho⟩
  let f : HolomorphicFunction E W :=
    ⟨g ∘ Subtype.val,fun y ↦ contMDiffAt_subtype_iff.mpr (hD y.property.2)⟩
  have hw : x ∈ W := ⟨hx,hd⟩
  refine ⟨W,inf_le_left,hw,f,(ofFun_eq_iff (contMDiffAt_extend f hw) hg).mpr ?_⟩
  filter_upwards [W.isOpen.mem_nhds hw] with y hy
  exact extend_apply f hy

end holomorphicGerms

end ComplexGeometry

module

public import ComplexGeometry.Sheaf.Stalk.StalkExact
public import ComplexGeometry.Sheaf.Coherent.FiniteCohomology
public import ComplexGeometry.Topology.FibreBundle.LocalProduct.FibreTube

/-!
# Germs of direct images at a chosen point of a fibre
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Oka.Transfer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M N : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] {p : M → N}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  (A : SheafOfModules.{0} (holomorphicStructureSheaf E M))
  {x : M} {y : N} {U : Opens N}

theorem exists_fibreGerm (e : p x = y)
    (v : moduleStalk ((holomorphicPushforward hp).obj A) y) :
    ∃ w : moduleStalk A x, ∀ (V : Opens N) (h : y ∈ V)
      (s : A.val.obj (op (fibreTube hp.continuous V))),
      moduleGerm ((holomorphicPushforward hp).obj A) h s = v →
      w = moduleGerm A (show x ∈ fibreTube hp.continuous V from show p x ∈ _ from e.symm ▸ h) s := by
  subst y
  obtain ⟨D,_,hd,t,rfl⟩ := exists_moduleGerm v (show p x ∈ (⊤ : Opens N) from trivial)
  refine ⟨moduleGerm A (show x ∈ fibreTube hp.continuous D from hd) t, ?_⟩
  intro V h s hs
  obtain ⟨W,hw,i,j,he⟩ := moduleGerm_eq hs
  let k : fibreTube hp.continuous W ≤ fibreTube hp.continuous V := fun _ hz ↦ i hz
  let l : fibreTube hp.continuous W ≤ fibreTube hp.continuous D := fun _ hz ↦ j hz
  have hx : x ∈ fibreTube hp.continuous W := hw
  exact (moduleGerm_res (A := A) l hx t).symm.trans
    ((congrArg (moduleGerm A hx) he.symm).trans (moduleGerm_res (A := A) k hx s))

def fibreGermFun (e : p x = y)
    (v : moduleStalk ((holomorphicPushforward hp).obj A) y) : moduleStalk A x :=
  (exists_fibreGerm hp A e v).choose

private theorem fibreGermFun_germ (e : p x = y) (h : y ∈ U)
    (s : A.val.obj (op (fibreTube hp.continuous U))) :
    fibreGermFun hp A e (moduleGerm ((holomorphicPushforward hp).obj A) h s) =
      moduleGerm A (show x ∈ fibreTube hp.continuous U from show p x ∈ _ from e.symm ▸ h) s :=
  (exists_fibreGerm hp A e _).choose_spec U h s rfl

/-- A germ on a tube gives a germ at any point of the central fibre. -/
def directStalkComponent (e : p x = y) :
    moduleStalk ((holomorphicPushforward hp).obj A) y →ₗ[ℂ] moduleStalk A x where
  toFun := fibreGermFun hp A e
  map_add' := by
    intro v w
    obtain ⟨D,_,hd,s,rfl⟩ := exists_moduleGerm v (show y ∈ (⊤ : Opens N) from trivial)
    obtain ⟨V,i,h,t,rfl⟩ := exists_moduleGerm w hd
    let k : fibreTube hp.continuous V ≤ fibreTube hp.continuous D := fun _ hz ↦ i hz
    have hx : x ∈ fibreTube hp.continuous V := show p x ∈ _ from e.symm ▸ h
    let t' : A.val.obj (op (fibreTube hp.continuous V)) := t
    rw [← moduleGerm_res (A := (holomorphicPushforward hp).obj A) i h s,
      ← map_add (moduleGerm ((holomorphicPushforward hp).obj A) h)]
    exact (fibreGermFun_germ hp A e h (rst A k s + t')).trans
      ((map_add (moduleGerm A hx) _ _).trans (congrArg₂ (· + ·)
        (fibreGermFun_germ hp A e h (rst A k s)).symm (fibreGermFun_germ hp A e h t).symm))
  map_smul' := by
    intro c v
    obtain ⟨D,_,hd,s,rfl⟩ := exists_moduleGerm v (show y ∈ (⊤ : Opens N) from trivial)
    have hx : x ∈ fibreTube hp.continuous D := show p x ∈ _ from e.symm ▸ hd
    rw [← moduleGerm_scalarEnd, ← scalarEnd_pushforward]
    exact (fibreGermFun_germ hp A e hd ((scalarEnd A c).val.app _ s)).trans
      ((moduleGerm_scalarEnd (A := A) hx c s).trans
        (congrArg (c • ·) (fibreGermFun_germ hp A e hd s).symm))

theorem directStalkComponent_germ (e : p x = y) (h : y ∈ U)
    (s : A.val.obj (op (fibreTube hp.continuous U))) :
    directStalkComponent hp A e (moduleGerm ((holomorphicPushforward hp).obj A) h s) =
      moduleGerm A (show x ∈ fibreTube hp.continuous U from show p x ∈ _ from e.symm ▸ h) s :=
  fibreGermFun_germ hp A e h s

/-- All the germs obtained from the same tube. -/
def directStalkMap (y : N) :
    moduleStalk ((holomorphicPushforward hp).obj A) y →ₗ[ℂ]
      (∀ x : ↥(p ⁻¹' {y}), moduleStalk A x.val) :=
  LinearMap.pi fun x ↦ directStalkComponent hp A (show p x.val = y from x.property)

end ComplexGeometry

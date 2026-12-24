import Papers.WP.Proof.Geometry.Node.ProjectiveConicPositiveO1

/-! One global comparison for coordinate-glued line sheaves,
via the actual ringed pullback adjunction. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ThreeChartLineSheaf
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

variable {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Fin 3 → Y.Opens)

abbrev pulledOpen (i : Fin 3) : X.Opens := f ⁻¹ᵁ U i

variable (g : ∀ i j, Γ(Y, U i ⊓ U j)ˣ)
variable (h : ∀ i j, Γ(X, pulledOpen f U i ⊓ pulledOpen f U j)ˣ)

/-- Ordinary compatibility of transition functions with the actual structure-sheaf ring map. -/
def TransitionCompatible : Prop := ∀ i j, (f.app (U i ⊓ U j)) (g i j).val = (h i j).val

lemma app_res {W V : Y.Opens} (e : V ≤ W) (a : Γ(Y, W)) :
    res X ((Opens.map f.base).map (homOfLE e)).le ((f.app W) a) =
      (f.app V) (res Y e a) := by
  exact (ConcreteCategory.congr_hom (f.naturality (homOfLE e).op) a).symm

variable (hc : TransitionCompatible f U g h)
include hc

lemma app_multiplier (W : Y.Opens) (i j : Fin 3) (hi : W ≤ U i) (hj : W ≤ U j) :
    (f.app W) (multiplier Y U g W i j hi hj) =
      multiplier X (pulledOpen f U) h (f ⁻¹ᵁ W) i j
        ((Opens.map f.base).map (homOfLE hi)).le
        ((Opens.map f.base).map (homOfLE hj)).le := by
  change (f.app W) (res Y (le_inf hi hj) (g i j).val) = _
  rw [← app_res]
  rw [hc i j]
  rfl

def coefficientPull (W : Y.Opens) (a : sections Y U g W) :
    sections X (pulledOpen f U) h (f ⁻¹ᵁ W) :=
  ⟨fun i => (f.app (W ⊓ U i)) (a.val i), by
    intro i j
    have ej := app_res f
      (show W ⊓ (U i ⊓ U j) ≤ W ⊓ U j from inf_le_inf le_rfl inf_le_right) (a.val j)
    have ei := app_res f
      (show W ⊓ (U i ⊓ U j) ≤ W ⊓ U i from inf_le_inf le_rfl inf_le_left) (a.val i)
    have e := congrArg (fun a => (f.app (W ⊓ (U i ⊓ U j))) a) (a.property i j)
    rw [map_mul, app_multiplier f U g h hc] at e
    exact ej.trans (e.trans (congrArg (fun b => _ * b) ei.symm))⟩

@[simp] lemma coefficientPull_coordinate (W : Y.Opens) (a : sections Y U g W) (i : Fin 3) :
    (coefficientPull f U g h hc W a).val i = (f.app (W ⊓ U i)) (a.val i) := rfl

lemma coefficientPull_restrict {W V : Y.Opens} (e : V ≤ W) (a : sections Y U g W) :
    coefficientPull f U g h hc V (restrict Y U g e a) =
      restrict X (pulledOpen f U) h ((Opens.map f.base).map (homOfLE e)).le
        (coefficientPull f U g h hc W a) := by
  apply Subtype.ext
  funext i
  exact (app_res f (inf_le_inf e le_rfl) (a.val i)).symm

/-- The actual map into the pushforward, linear over the original target structure sheaf. -/
def coefficientPushforward : lineSheaf Y U g ⟶
    (Scheme.Modules.pushforward f).obj (lineSheaf X (pulledOpen f U) h) where
  val.app W := by
    let N : ModuleCat Γ(Y, W.unop) :=
      ((Scheme.Modules.pushforward f).obj (lineSheaf X (pulledOpen f U) h)).val.obj W
    letI : Module Γ(Y, W.unop) N := N.isModule
    exact ModuleCat.ofHom (Y := N)
      { toFun := coefficientPull f U g h hc W.unop
        map_add' := by
          intro a b
          apply Subtype.ext
          funext i
          exact map_add _ _ _
        map_smul' := by
          intro r a
          apply Subtype.ext
          funext i
          have e := app_res f (inf_le_left : W.unop ⊓ U i ≤ W.unop) r
          exact (map_mul (f.app (W.unop ⊓ U i)).hom _ _).trans
            (congrArg (fun b : Γ(X, f ⁻¹ᵁ (W.unop ⊓ U i)) =>
              b * (f.app (W.unop ⊓ U i)) (a.val i)) e.symm) }

  val.naturality e := by
    ext a
    exact coefficientPull_restrict f U g h hc e.unop.le a

/-- A single global comparison, not a choice of separate isomorphisms on charts. -/
def pullbackComparison : (Scheme.Modules.pullback f).obj (lineSheaf Y U g) ⟶
    lineSheaf X (pulledOpen f U) h :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (coefficientPushforward f U g h hc)

@[simp] theorem pullbackComparison_adjunction :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (pullbackComparison f U g h hc) = coefficientPushforward f U g h hc :=
  Equiv.apply_symm_apply _ _

end WP.Geometry.ThreeChartLineSheaf

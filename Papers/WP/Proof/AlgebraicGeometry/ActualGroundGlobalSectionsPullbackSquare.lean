import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePullbackSections
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenFrameAdjoint

/-! An equality of the original module transports along a commuting scheme square
induces the literal commuting square of global sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev adj {X Y : Scheme.{0}} (u : Y ⟶ X)
    {M : X.Modules} {N : Y.Modules} (a : (Scheme.Modules.pullback u).obj M ⟶ N) :=
  (Scheme.Modules.pullbackPushforwardAdjunction u).homEquiv M N a

private abbrev composePullback {X Y Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X)
    {M : X.Modules} {N : Y.Modules} {L : Z.Modules}
    (a : (Scheme.Modules.pullback g).obj M ⟶ N)
    (b : (Scheme.Modules.pullback f).obj N ⟶ L) :=
  (Scheme.Modules.pullbackComp f g).inv.app M ≫ (Scheme.Modules.pullback f).map a ≫ b

private theorem adj_comp_top {X Y Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X)
    {M : X.Modules} {N : Y.Modules} {L : Z.Modules}
    (a : (Scheme.Modules.pullback g).obj M ⟶ N)
    (b : (Scheme.Modules.pullback f).obj N ⟶ L)
    (s : Γ(M, ⊤)) :
    (adj (f ≫ g) (composePullback f g a b)).app ⊤ s =
      (adj f b).app ⊤ ((adj g a).app ⊤ s) := by
  have h : adj (f ≫ g) (composePullback f g a b) =
      adj g (adj f ((Scheme.Modules.pullback f).map a ≫ b)) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app L :=
    actualModulePullbackAdjoint_comp f g ((Scheme.Modules.pullback f).map a ≫ b)
  let m := adj f b
  have h₁ : adj f ((Scheme.Modules.pullback f).map a ≫ b) = a ≫ m :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_left a b
  have h₂ : adj g (a ≫ m) = adj g a ≫ (Scheme.Modules.pushforward g).map m :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv_naturality_right a m
  rw [h₁, h₂] at h
  have h' := congrArg (fun z : M ⟶ (Scheme.Modules.pushforward (f ≫ g)).obj L => z.app ⊤ s) h
  rw [schemeHom_comp_apply, schemeHom_comp_apply, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app] at h'
  exact h'

private theorem adj_congr_top {X Y : Scheme.{0}} {f g : Y ⟶ X} (h : f = g)
    {M : X.Modules} {N : Y.Modules} (a : (Scheme.Modules.pullback g).obj M ⟶ N)
    (s : Γ(M, ⊤)) :
    (adj f ((Scheme.Modules.pullbackCongr h).hom.app M ≫ a)).app ⊤ s =
      (adj g a).app ⊤ s := by
  subst g
  have he : (Scheme.Modules.pullbackCongr (rfl : f = f)).hom.app M = 𝟙 _ := rfl
  rw [he, Category.id_comp]

variable {R A T B : Type} [CommRing R] [CommRing A] [CommRing T] [CommRing B]
  [Algebra R A] [Algebra R T] [Algebra A B] [Algebra T B]
  {X Y X' Y' : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of A)}
  {q' : X' ⟶ Spec (CommRingCat.of T)} {p' : Y' ⟶ Spec (CommRingCat.of B)}
  {u : Y ⟶ X} {v : X' ⟶ X} {w : Y' ⟶ Y} {u' : Y' ⟶ X'}
  (hu : u ≫ q = p ≫ Spec.algebraMap R A) (hu' : u' ≫ q' = p' ≫ Spec.algebraMap T B)
  (hv : v ≫ q = q' ≫ Spec.algebraMap R T) (hw : w ≫ p = p' ≫ Spec.algebraMap A B)
  (h : u' ≫ v = w ≫ u)
  (M : X.Modules) (N : Y.Modules) (M' : X'.Modules) (N' : Y'.Modules)
  (α : (Scheme.Modules.pullback u).obj M ⟶ N)
  (β : (Scheme.Modules.pullback u').obj M' ⟶ N')
  (e : (Scheme.Modules.pullback v).obj M ⟶ M')
  (f : (Scheme.Modules.pullback w).obj N ⟶ N')

/-- The four exact section maps commute when the two original composite
module morphisms agree under the actual pullback comparison. -/
theorem actualGroundPullbackTopSections_square
    (hM : composePullback u' v e β =
      (Scheme.Modules.pullbackCongr h).hom.app M ≫ composePullback w u α f)
    (s : ((affineGroundModuleSheafFunctor q).obj M).obj.obj (op ⊤)) :
    actualGroundPullbackSection q' p' u' hu' M' N' β ⊤
        (actualGroundPullbackSection q q' v hv M M' e ⊤ s) =
      actualGroundPullbackSection p p' w hw N N' f ⊤
        (actualGroundPullbackSection q p u hu M N α ⊤ s) := by
  change (adj u' β).app ⊤ ((adj v e).app ⊤ s) =
    (adj w f).app ⊤ ((adj u α).app ⊤ s)
  rw [← adj_comp_top u' v e β, ← adj_comp_top w u α f, hM]
  exact adj_congr_top h _ s

end WP.AlgebraicGeometry.MarkedCurves

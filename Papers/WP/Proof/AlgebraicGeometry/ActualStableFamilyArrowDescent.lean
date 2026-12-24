import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyOverPullback
import Mathlib.AlgebraicGeometry.Cover.Directed

/-! Descent of Cartesian arrows between the actual marked families, with
prescribed base map and no restrictions on the target. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

/-- A cover indexed by every affine open in the test scheme. -/
def affineBasis (T : Scheme.{0}) : T.OpenCover :=
  .mkOfCovers T.affineOpens (fun i => Spec Γ(T, i.val)) (fun i => stableAffineOpenBase i)
    (fun x => by
      obtain ⟨V, hV, hx, _⟩ := Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens (Opens.mem_top x)
      refine ⟨⟨V, hV⟩, ?_⟩
      change x ∈ (stableAffineOpenBase ⟨V, hV⟩).opensRange
      rw [IsAffineOpen.opensRange_fromSpec]
      exact hx)

instance affineBasisOrder (T : Scheme.{0}) : Preorder (affineBasis T).I₀ :=
  inferInstanceAs (Preorder T.affineOpens)

instance affineBasisDirected (T : Scheme.{0}) : (affineBasis T).LocallyDirected := by
  apply Scheme.Cover.LocallyDirected.ofIsBasisOpensRange
  · intro i j
    change _ ↔ (stableAffineOpenBase (S := T) i).opensRange ≤ (stableAffineOpenBase j).opensRange
    rw [IsAffineOpen.opensRange_fromSpec, IsAffineOpen.opensRange_fromSpec]
    rfl
  · apply Opens.isBasis_iff_nbhd.mpr
    intro V x hx
    obtain ⟨W, hW, hxW, hs⟩ := Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens hx
    exact ⟨W, ⟨⟨W, hW⟩, (show IsAffineOpen W from hW).opensRange_fromSpec⟩, hxW, hs⟩

variable {U : Scheme.{0}} {g n : ℕ} {X Y : StableMarkedFamilyOver U g n}

/-- Any Cartesian family of restrictions over a covering family detects
arrows, even when the chosen restrictions are not the canonical pullbacks. -/
theorem arrow_ext_of_openCover (D : X.base.OpenCover)
    (W : ∀ _ : D.I₀, StableMarkedFamilyOver U g n)
    (k : ∀ i : D.I₀, W i ⟶ X) (he : ∀ i, (W i).base = D.X i)
    (hk : ∀ i, (k i).baseMap = eqToHom (he i) ≫ D.f i)
    (a b : X ⟶ Y) (hab : ∀ i, k i ≫ a = k i ≫ b) : a = b := by
  apply Arrow.ext
  · apply Scheme.Cover.hom_ext D
    intro i
    apply (cancel_epi (eqToHom (he i))).mp
    rw [← Category.assoc, ← Category.assoc, ← hk]
    exact congrArg Arrow.baseMap (hab i)
  · apply Scheme.Cover.hom_ext (D.pullback₁ X.family.prestable.projection)
    intro i
    let p := X.family.prestable.projection
    let t := (W i).family.prestable.projection
    have P : IsPullback (k i).totalMap (t ≫ eqToHom (he i)) p (D.f i) := by
      have e : IsPullback (k i).totalMap t p (eqToHom (he i) ≫ D.f i) := by
        rw [← hk]
        exact (k i).square
      exact e.paste_vert (IsPullback.of_vert_isIso
        (show CommSq (eqToHom (he i) ≫ D.f i) (eqToHom (he i)) (𝟙 _) (D.f i) from
          ⟨Category.comp_id _⟩))
    apply (cancel_epi P.isoPullback.hom).mp
    change P.isoPullback.hom ≫ pullback.fst p (D.f i) ≫ a.totalMap =
      P.isoPullback.hom ≫ pullback.fst p (D.f i) ≫ b.totalMap
    rw [← Category.assoc, ← Category.assoc, P.isoPullback_hom_fst]
    exact congrArg Arrow.totalMap (hab i)

variable (D : X.base.OpenCover) [Category D.I₀] [D.LocallyDirected]
    [∀ i, IsLocallyNoetherian (D.X i)]

/-- A compatible family of Cartesian arrows on a locally directed open
cover glues with the prescribed map of bases and all ordered marks. -/
theorem glue_arrows (y : X.base ⟶ Y.base) (f : ∀ i : D.I₀, X.pull (D.f i) ⟶ Y)
    (hf : ∀ i, (f i).baseMap = D.f i ≫ y)
    (agree : ∀ {i j : D.I₀} (k : X.pull (D.f i) ⟶ X.pull (D.f j)),
      k ≫ X.pullMap (D.f j) = X.pullMap (D.f i) → k ≫ f j = f i) :
    ∃ a : X ⟶ Y, a.baseMap = y ∧ ∀ i, X.pullMap (D.f i) ≫ a = f i := by
  let p := X.family.prestable.projection
  let B := D.pullback₁ p
  let g (i : B.I₀) := (f i).totalMap
  have h {i j : B.I₀} (v : i ⟶ j) : Scheme.Cover.trans B v ≫ g j = g i := by
    obtain ⟨k, ⟨_, hk⟩, _⟩ := lift_unique (X.pullMap (D.f i)) (X.pullMap (D.f j))
      (Scheme.Cover.trans D v) (Scheme.Cover.trans_map D v)
    have ht : k.totalMap = Scheme.Cover.trans B v := by
      apply (cancel_mono (B.f j)).mp
      rw [Scheme.Cover.trans_map B]
      exact congrArg Arrow.totalMap hk
    rw [← ht]
    exact congrArg Arrow.totalMap (agree k hk)
  let b := Scheme.OpenCover.glueMorphismsOfLocallyDirected B g h
  have hb (i : D.I₀) : (X.pullMap (D.f i)).totalMap ≫ b = (f i).totalMap :=
    Scheme.OpenCover.map_glueMorphismsOfLocallyDirected B g h i
  have hbase : y ≫ Y.ground = X.ground := by
    apply Scheme.Cover.hom_ext D
    intro i
    rw [← Category.assoc, ← hf]
    exact (f i).ground_eq
  have hs : IsPullback b p Y.family.prestable.projection y := by
    apply IsPullback.flip
    apply Scheme.isPullback_of_openCover p b y Y.family.prestable.projection D
    intro i
    rw [show B.f i ≫ b = (f i).totalMap from hb i, ← hf]
    exact (f i).square.flip
  have hm (l : Fin n) : X.family.prestable.marks l ≫ b = y ≫ Y.family.prestable.marks l := by
    apply Scheme.Cover.hom_ext D
    intro i
    have hm' : (X.pull (D.f i)).family.prestable.marks l ≫ (X.pullMap (D.f i)).totalMap =
        D.f i ≫ X.family.prestable.marks l := (X.pullMap (D.f i)).marks l
    rw [← Category.assoc, ← hm', Category.assoc, hb, (f i).marks, hf, Category.assoc]
  exact ⟨⟨y, b, hbase, hs, hm⟩, rfl, fun i => Arrow.ext (hf i).symm (hb i)⟩

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

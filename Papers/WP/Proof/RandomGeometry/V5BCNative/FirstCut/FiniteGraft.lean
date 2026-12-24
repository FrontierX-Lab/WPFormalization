import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.SpinePath
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.FullPrefixLaw

/-! A literal finite continuation is kept as a terminal tree, not erased to
nil. This structural dictionary uses the original surviving-mark coordinates. -/
noncomputable section
namespace WP.V5.Brownian.BC.FirstCut
open Common Common.Followup WP.V5.Brownian.BC.Geometry CyclicReroot

lemma native_decode_legacy (s : Shape) (x : Coordinates s) :
    decode s x = WP.V5.BC.decode s x := by
  induction s with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    have hf : WP.V5.BC.firstAngles l r x = firstAngles l r x := rfl
    have hL : WP.V5.BC.leftCoordinates l r x = leftCoordinates l r x := by
      funext i
      apply congrArg x
      apply Fin.ext
      rfl
    have hR : WP.V5.BC.rightCoordinates l r x = rightCoordinates l r x := by
      funext i
      apply congrArg x
      apply Fin.ext
      rfl
    simp only [decode,WP.V5.BC.decode]
    rw [hf,hL,hR,hl,hr]

/-- All full finite side trees and both orientations, with a literal retained
continuation T at the terminal hole. This is not a geometry decoder. -/
def graftPrefix : (h : ℕ) → PrefixData h → AngleTree → AngleTree :=
  Nat.rec (motive := fun h => PrefixData h → AngleTree → AngleTree)
    (fun _ T => T)
    (fun _ rec p T =>
      if (p 0).1 then
        .node (spineAngles (p 0)) (rec (fun i => p i.succ) T)
          (decode (sideTree (p 0)).1 (sideTree (p 0)).2)
      else
        .node (spineAngles (p 0)) (decode (sideTree (p 0)).1 (sideTree (p 0)).2)
          (rec (fun i => p i.succ) T))

theorem graftPrefix_zero (p : PrefixData 0) (T : AngleTree) : graftPrefix 0 p T = T := rfl

theorem graftPrefix_succ (h : ℕ) (p : PrefixData (h+1)) (T : AngleTree) :
    graftPrefix (h+1) p T =
      if (p 0).1 then
        .node (spineAngles (p 0)) (graftPrefix h (fun i => p i.succ) T)
          (decode (sideTree (p 0)).1 (sideTree (p 0)).2)
      else
        .node (spineAngles (p 0)) (decode (sideTree (p 0)).1 (sideTree (p 0)).2)
          (graftPrefix h (fun i => p i.succ) T) := rfl

/-- The ordered prefix is the original legacy continuous context, with the
same entire residual tree at the hole. No finite tree law is assumed. -/
theorem graftPrefix_unpack (c : WP.V5.BC.PrefixContext Unit) :
    ∀ (x : WP.V5.BC.Coordinates (c.plug .nil)) (T : AngleTree),
      graftPrefix c.depth (unpackPrefix c x) T = (WP.V5.BC.decodeContext c x).plug T := by
  induction c with
  | hole => intro x T; rfl
  | left u s c ih =>
    cases u
    intro x T
    simp [unpackPrefix,WP.V5.BC.PrefixContext.depth,graftPrefix_succ,
      spineAngles,finiteType,continuationType,sideTree,
      WP.V5.BC.decodeContext,WP.V5.BC.PrefixContext.plug,ih,native_decode_legacy]
    rfl
  | right u s c ih =>
    cases u
    intro x T
    simp [unpackPrefix,WP.V5.BC.PrefixContext.depth,graftPrefix_succ,
      spineAngles,finiteType,continuationType,sideTree,
      WP.V5.BC.decodeContext,WP.V5.BC.PrefixContext.plug,ih,native_decode_legacy]
    rfl

/-- The SAME decoded whole finite tree, not just its component shape, is
reconstructed with all original sides and the exact residual child. -/
theorem actual_decomposed_tree (c : WP.V5.BC.PrefixContext Unit) (t : Shape)
    (x : Coordinates (c.plug t)) :
    decode (c.plug t) x = graftPrefix c.depth (unpackPrefix c (WP.V5.BC.splitContext c t x).1)
      (decode t (WP.V5.BC.splitContext c t x).2) := by
  rw [graftPrefix_unpack]
  simp only [native_decode_legacy]
  exact WP.V5.BC.decode_splitContext c t x

/-- Native N counts nonroot leaves; the retained terminal child has exactly
N−M leaves. Its positive size is never replaced by the prefix's artificial nil. -/
theorem actual_residual_nonroot_count (c : WP.V5.BC.PrefixContext Unit) (t : Shape)
    (x : Coordinates (c.plug t)) :
    (decode t (WP.V5.BC.splitContext c t x).2).numLeaves =
      (c.plug t).numLeaves - prefixMass c.depth (unpackPrefix c (WP.V5.BC.splitContext c t x).1) := by
  rw [native_decode_legacy,WP.V5.BC.decode_numLeaves,unpackPrefix_mass,
    WP.V5.BC.PrefixContext.plug_numLeaves]
  omega

end WP.V5.Brownian.BC.FirstCut

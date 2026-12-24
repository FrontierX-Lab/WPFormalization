import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSheetPacket

/-! Disjoint measurable base sets with all of their target lifts retained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch
open Forget

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {F : LocalMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision e M N} {h : e = d + 1}



variable (F) (h : e = d + 1) (u : Cutoff Q) (v : Cutoff P)

structure Blocks where
  packet : ℕ → Packet F h u v
  cell : ℕ → Set (RealModel e)
  measurable : ∀ n, MeasurableSet (cell n)
  inside : ∀ n, cell n ⊆ Function.support u.realWeight
  valid : ∀ n, ∀ x ∈ cell n, (packet n).Valid x
  disjoint : Pairwise (Function.onFun Disjoint cell)
  cover : ∀ x ∈ Function.support u.realWeight,
    Function.Surjective (fderiv ℝ (F.onChart u.target) x) → x ∈ ⋃ n, cell n

theorem blocks : Nonempty (Blocks F h u v) := by
  classical
  let G (U : Set (RealModel e)) := ∃ A : Packet F h u v, ∀ x ∈ U, A.Valid x
  let T := Function.support u.realWeight
  let s := {x | x ∈ T ∧ Function.Surjective (fderiv ℝ (F.onChart u.target) x)}
  have hz : G ∅ := by
    exact ⟨⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim⟩,fun _ h => h.elim⟩
  have hl : ∀ x ∈ s, ∃ U ∈ 𝓝 x, G U := by
    intro x hx
    obtain ⟨A,hA⟩ := has_packet F h u v hx.1 hx.2
    exact ⟨{y | A.Valid y},hA,A,fun _ hy => hy⟩
  have hm : ∀ U V, V ⊆ U → G U → G V := by
    rintro U V h ⟨A,hA⟩
    exact ⟨A,fun x hx => hA x (h hx)⟩
  obtain ⟨W,hw,ha,hc,hd⟩ := Patch.local_cover hz hl hm
  unfold G at ha
  choose A hA using ha
  have ht : MeasurableSet T :=
    (isOpen_ne_fun u.smoothReal.continuous (continuous_const (y := (0 : ℝ)))).measurableSet
  refine ⟨⟨A,fun n => W n ∩ T,fun n => (hw n).inter ht,fun _ => Set.inter_subset_right,
    fun n x hx => hA n x hx.1,?_,?_⟩⟩
  · exact fun _ _ h => (hd h).mono Set.inter_subset_left Set.inter_subset_left
  intro x hx hs
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (hc (show x ∈ s from ⟨hx,hs⟩))
  exact Set.mem_iUnion.mpr ⟨n,hn,hx⟩

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision

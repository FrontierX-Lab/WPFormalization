import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ContinuousRetwistMarkedGenerators

/-! Exact real-time changes of original placed transition words, including
the normalized placement changes along the same labelled spanning tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.RandomGeometry.PlanarCut GraphSeam
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar
open WP.V5.RootedHolonomy.PositiveFrame (project)

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r} {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ)

local notation "X" => (Fin r → ℝ)
local notation "a[" i "]" => D.edgeVertex (i,0)
local notation "b[" i "]" => D.edgeVertex (i,1)

/-- The change of the underlying physical sewing map is left
multiplication by the unreduced arclength difference in the original frame. -/
theorem physicalRetwist_motion_difference (s t : X) (i : Fin r) :
    (F.physicalRetwist t).motion i =
      physicalAxisTranslation (F.frame i 1) (t i - s i) * (F.physicalRetwist s).motion i := by
  let P := F.frame i 1
  change project (P * diagonal (t i) * P⁻¹) * F.motion i =
    project (P * diagonal (t i - s i) * P⁻¹) * (project (P * diagonal (s i) * P⁻¹) * F.motion i)
  rw [←mul_assoc,←map_mul]
  congr 1
  rw [show t i = (t i - s i) + s i by ring,diagonal_add]
  group

variable (q : Fin D.components → C(Fin r → ℝ,PSL2))

local notation "P[" s ";" t ";" c "]" => (q c t * (q c s)⁻¹)

/-- In the original placed group, a directed forward word changes by the
actual axial slide and the two literal placement changes. -/
theorem original_prescribed_forward_retwist_word (s t : X) (i : Fin r) :
    (F.physicalRetwist t).forward (fun c => q c t) i =
      P[s;t;b[i]] * (q (b[i]) s * physicalAxisTranslation (F.frame i 1) (t i - s i) * (q (b[i]) s)⁻¹) *
        (F.physicalRetwist s).forward (fun c => q c s) i * (P[s;t;a[i]])⁻¹ := by
  rw [forward,F.physicalRetwist_motion_difference s t i,forward]
  group

/-- Across any unchanged labelled tree edge, the original normalized
placement change is the same group element at both adjacent chambers. -/
theorem original_retwist_placement_ratio_of_unchanged_edge
    (s t : X) (T : SimpleGraph (Fin D.components)) (label : T.edgeSet → Fin r)
    (hLabel : ∀ e, edgePair D (label e) = e.val)
    (hTree : ∀ e u, q b[label e] u * (F.physicalRetwist u).motion (label e) = q a[label e] u)
    {a b : Fin D.components} (hAB : T.Adj a b) (h : t (label ⟨s(a,b),T.mem_edgeSet.mpr hAB⟩) =
      s (label ⟨s(a,b),T.mem_edgeSet.mpr hAB⟩)) :
    P[s;t;a] = P[s;t;b] := by
  let j : T.edgeSet := ⟨s(a,b),T.mem_edgeSet.mpr hAB⟩
  let i := label j
  have hMot : (F.physicalRetwist t).motion i = (F.physicalRetwist s).motion i := by
    change project (F.frame i 1 * diagonal (t i) * (F.frame i 1)⁻¹) * F.motion i =
      project (F.frame i 1 * diagonal (s i) * (F.frame i 1)⁻¹) * F.motion i
    rw [show t i = s i from h]
  have hEq : P[s;t;a[i]] = P[s;t;b[i]] := by
    dsimp only [i] at hMot ⊢
    rw [←hTree j t,←hTree j s,hMot]
    group
  obtain ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ := Sym2.eq_iff.mp (hLabel j)
  · change a[i] = a at h₀
    change b[i] = b at h₁
    rwa [h₀,h₁] at hEq
  · change a[i] = b at h₀
    change b[i] = a at h₁
    rw [h₀,h₁] at hEq
    exact hEq.symm

/-- The placement ratio stays constant along every path which avoids the
specified moved edge, even when parallel edges share their endpoints. -/
theorem original_retwist_placement_ratio_along_unchanged
    (s t : X) (T : SimpleGraph (Fin D.components)) (label : T.edgeSet → Fin r)
    (hLabel : ∀ e, edgePair D (label e) = e.val)
    (hTree : ∀ e u, q b[label e] u * (F.physicalRetwist u).motion (label e) = q a[label e] u)
    (i : Fin r) (hOther : ∀ j, j ≠ i → t j = s j)
    {a b : Fin D.components}
    (hPath : Relation.ReflTransGen (fun a b => ∃ h : T.Adj a b, label ⟨s(a,b),T.mem_edgeSet.mpr h⟩ ≠ i) a b) :
    P[s;t;a] = P[s;t;b] := by
  induction hPath with
  | refl => rfl
  | tail _ h ih =>
      obtain ⟨he,hne⟩ := h
      exact ih.trans (F.original_retwist_placement_ratio_of_unchanged_edge q s t T label hLabel hTree he (hOther _ hne))

/-- A genuine loop cannot be a labelled spanning-tree edge. Moving just
that original waist fixes every placement, while its original forward
stable word is left multiplied by the actual physical axial translation. -/
theorem original_retwist_single_loop_placements_and_letter
    (s t : X) (T : SimpleGraph (Fin D.components)) (label : T.edgeSet → Fin r) (hT : T.Connected)
    (hLabel : ∀ e, edgePair D (label e) = e.val)
    (hTree : ∀ e u, q b[label e] u * (F.physicalRetwist u).motion (label e) = q a[label e] u)
    (root : Fin D.components) (hRoot : q root = 1)
    (i : Fin r) (hLoop : a[i] = b[i]) (hOther : ∀ j, j ≠ i → t j = s j) :
    (∀ c, q c t = q c s) ∧
    (F.physicalRetwist t).forward (fun c => q c t) i =
      (q b[i] s * physicalAxisTranslation (F.frame i 1) (t i - s i) * (q b[i] s)⁻¹) *
        (F.physicalRetwist s).forward (fun c => q c s) i := by
  have hn {a b : Fin D.components} (h : T.Adj a b) : label ⟨s(a,b),T.mem_edgeSet.mpr h⟩ ≠ i := by
    intro he
    have hE := hLabel ⟨s(a,b),T.mem_edgeSet.mpr h⟩
    rw [he] at hE
    obtain ⟨ha,hb⟩ | ⟨ha,hb⟩ := Sym2.eq_iff.mp hE
    · exact h.ne (ha.symm.trans (hLoop.trans hb))
    · exact h.ne (hb.symm.trans (hLoop.symm.trans ha))
  have hf (c : Fin D.components) : q c t = q c s := by
    have hPath := hT.preconnected root c
    rw [SimpleGraph.reachable_iff_reflTransGen] at hPath
    have hP : Relation.ReflTransGen
        (fun a b => ∃ h : T.Adj a b, label ⟨s(a,b),T.mem_edgeSet.mpr h⟩ ≠ i) root c := by
      induction hPath with
      | refl => exact .refl
      | tail _ he ih => exact ih.tail ⟨he,hn he⟩
    have hRatio := F.original_retwist_placement_ratio_along_unchanged q s t T label hLabel hTree i hOther hP
    have hS : q root s = 1 := congrArg (fun a : C(Fin r → ℝ,PSL2) => a s) hRoot
    have hT' : q root t = 1 := congrArg (fun a : C(Fin r → ℝ,PSL2) => a t) hRoot
    rw [hS,hT',inv_one,mul_one] at hRatio
    exact mul_inv_eq_one.mp hRatio.symm
  refine ⟨hf,?_⟩
  rw [F.original_prescribed_forward_retwist_word q s t i]
  rw [hf (a[i]),hf (b[i]),mul_inv_cancel,mul_inv_cancel,one_mul,inv_one,mul_one]

/-- If this named edge lies in the original tree, the two actual placement
changes differ by exactly the placed signed slide along that edge. -/
theorem original_retwist_tree_placement_at_seam
    (s t : X) (T : SimpleGraph (Fin D.components)) (label : T.edgeSet → Fin r)
    (hTree : ∀ e u, q b[label e] u * (F.physicalRetwist u).motion (label e) = q a[label e] u)
    (e : T.edgeSet) :
    P[s;t;a[label e]] = P[s;t;b[label e]] *
      (q b[label e] s * physicalAxisTranslation (F.frame (label e) 1) (t (label e) - s (label e)) * (q b[label e] s)⁻¹) := by
  rw [←hTree e t,←hTree e s,F.physicalRetwist_motion_difference s t (label e)]
  group

#print axioms original_retwist_placement_ratio_along_unchanged
#print axioms original_retwist_single_loop_placements_and_letter
#print axioms original_retwist_tree_placement_at_seam

#print axioms physicalRetwist_motion_difference
#print axioms original_prescribed_forward_retwist_word
#print axioms original_retwist_placement_ratio_of_unchanged_edge

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

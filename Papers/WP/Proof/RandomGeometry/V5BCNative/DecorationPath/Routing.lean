import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.Length

/-! Finite routes entirely within REAL patch triangles. The same length
bounds every completion, and is Borel in the actual finite point coordinates.
The existence/selection of such a route is a separate OWN obligation. -/
noncomputable section
set_option maxHeartbeats 4000000
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.DecorationPath
open Common VertexRoot
open WP.V5.Brownian.BC.Geometry

abbrev PatchPoint (p : PatchShape) := InteriorIndex p × Triangle

def patchEmbed (g : GraftedData) (q : PatchPoint g.patch) : GraftRawPoint g := (Sum.inl q.1,q.2)

open Classical in
def patchCharge (p : PatchShape) (q r : PatchPoint p) : ℝ :=
  if q.1=r.1 then dist q.2.val r.2.val else 0

def patchLength (p : PatchShape) (n : ℕ) (q : Fin (n+1) → PatchPoint p) : ℝ :=
  ∑ i : Fin n, patchCharge p (q i.castSucc) (q i.succ)

/-- Literal same-piece or original patch edge identifications only. -/
def PatchChainAdmissible (p : PatchShape) (x : Coordinates p.shape) (n : ℕ)
    (q : Fin (n+1) → PatchPoint p) : Prop :=
  ∀ i : Fin n, (q i.castSucc).1=(q i.succ).1 ∨
    GluePair (.inl ⟨p.shape,x⟩)
      (interiorGeometricVertex p x (q i.castSucc).1,(q i.castSucc).2)
      (interiorGeometricVertex p x (q i.succ).1,(q i.succ).2) ∨
    GluePair (.inl ⟨p.shape,x⟩)
      (interiorGeometricVertex p x (q i.succ).1,(q i.succ).2)
      (interiorGeometricVertex p x (q i.castSucc).1,(q i.castSucc).2)

lemma patch_chain_admissible (g : GraftedData) (n : ℕ) (q : Fin (n+1) → PatchPoint g.patch)
    (hq : PatchChainAdmissible g.patch g.angles n q) :
    ChainAdmissible g n (fun i => patchEmbed g (q i)) := by
  intro i
  rcases hq i with h | h | h
  · exact Or.inl (congrArg Sum.inl h)
  · exact Or.inr (Or.inl (Or.inl ⟨(q i.castSucc).1,(q i.succ).1,
      (q i.castSucc).2,(q i.succ).2,rfl,rfl,h⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨(q i.succ).1,(q i.castSucc).1,
      (q i.succ).2,(q i.castSucc).2,rfl,rfl,h⟩))

lemma patch_length_eq (g : GraftedData) (n : ℕ) (q : Fin (n+1) → PatchPoint g.patch) :
    finiteChainLength g n (fun i => patchEmbed g (q i))=patchLength g.patch n q := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (q i.castSucc).1=(q i.succ).1
  · simp only [chainCharge,patchCharge,patchEmbed,h,↓reduceIte]
  · simp only [chainCharge,patchCharge,patchEmbed,Sum.inl.injEq,h,↓reduceIte]

/-- The right side is literal finite patch data, independent of ALL children
and any finite/infinite completion. Normal R concerns the fixed chain metric. -/
lemma actual_patch_distance_le_length (g : GraftedData) (R : GraftMetricRegularity g)
    (n : ℕ) (q : Fin (n+1) → PatchPoint g.patch)
    (hq : PatchChainAdmissible g.patch g.angles n q) :
    dist (graftProjection g R (patchEmbed g (q 0)))
      (graftProjection g R (patchEmbed g (q ⟨n,by omega⟩))) ≤ patchLength g.patch n q := by
  have he := actual_projection_distance_le_length g R n
    (fun i => patchEmbed g (q i)) (patch_chain_admissible g n q hq)
  rw [patch_length_eq g n q] at he
  exact he

lemma measurable_patchLength (p : PatchShape) (n : ℕ) : Measurable (patchLength p n) := by
  classical
  apply Finset.measurable_sum
  intro i _
  have ha (j : Fin (n+1)) : Measurable (fun q : Fin (n+1) → PatchPoint p => (q j).1) :=
    measurable_fst.comp (measurable_pi_apply j)
  have hz (j : Fin (n+1)) : Measurable (fun q : Fin (n+1) → PatchPoint p => (q j).2.val) :=
    measurable_subtype_coe.comp (measurable_snd.comp (measurable_pi_apply j))
  exact Measurable.ite (measurableSet_eq_fun (ha i.castSucc) (ha i.succ))
    ((hz i.castSucc).dist (hz i.succ)) measurable_const

/-- When an actual route from the stored area point to the chosen cut-edge
midpoint has been constructed, this is its distance bound in EVERY completion.
No existence or measurability of a selected route is asserted by this lemma. -/
lemma actual_root_to_cutpoint_bound (g : GraftedData) (R : GraftMetricRegularity g)
    (hp : 0<associatedCount g.patch) (j : BlackPort g.patch) (n : ℕ)
    (q : Fin (n+1) → PatchPoint g.patch) (hq : PatchChainAdmissible g.patch g.angles n q)
    (hstart : q 0=(g.mark.1,g.mark.2.2))
    (hend : q ⟨n,by omega⟩=(portInterior g.patch hp j,portTrianglePoint g.patch g.angles hp j)) :
    dist (graftedAreaRoot g R) (graftProjection g R (portChildPoint g j)) ≤ patchLength g.patch n q := by
  rw [←port_midpoints_same_projection g hp j R]
  have h := actual_patch_distance_le_length g R n q hq
  simpa only [hstart,hend,patchEmbed,graftedAreaRoot,graftPiece,portPatchPoint] using h

end WP.V5.Brownian.BC.DecorationPath

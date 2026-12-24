import Papers.WP.Proof.Local.SlotPatternQuotient.Finite
import Papers.WP.Proof.Local.SourceSlotRealization.ActualRecovery
import Papers.WP.Proof.Local.RootedCutSymmetry.Actual

/-! Exact ORIGINAL full-orbifold orientation coefficient. Vertex rigidity
retains every independent loop-side flip; it does not set their index to one. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped Classical BigOperators ENNReal
universe u v w z
namespace WP.V5.SlotQuotient
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.ActualCutFibres WP.Critical WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedGenus WP.V5.Stage1.CarrierCut
open WP.V5.DecoratedRootedSymmetry
variable {n r : ℕ} (D : MulticurveCutData n r)

def loopEdges : Finset (Fin r) :=
  Finset.univ.filter (fun e=>D.edgeVertex (e,0)=D.edgeVertex (e,1))
@[simp] theorem mem_loopEdges (e : Fin r) :
    e∈loopEdges D ↔ D.edgeVertex (e,0)=D.edgeVertex (e,1) := by simp [loopEdges]

def extendLoop (b : {e // e∈loopEdges D}→Bool) (e : Fin r) : Bool :=
  if he:e∈loopEdges D then b ⟨e,he⟩ else false

/-- Every allowed actual side flip is freely chosen on exactly the loops. -/
def loopFlipEquiv
    (hiff : ∀b:Fin r→Bool,D.FlipPreserves b ↔ ∀e,b e=true→e∈loopEdges D) :
    {b:Fin r→Bool // D.FlipPreserves b}≃({e // e∈loopEdges D}→Bool) where
  toFun:=fun b e=>b.val e.val
  invFun:=fun b=>⟨extendLoop D b,(hiff _).mpr (by
    intro e he
    by_contra hn
    simp only [extendLoop,dite_eq_right hn,Bool.false_eq_true] at he)⟩
  left_inv:=by
    intro b
    apply Subtype.ext
    funext e
    by_cases he:e∈loopEdges D
    · simp only [extendLoop,dite_eq_left he]
    · have hb : b.val e=false := by
        cases hf:b.val e with
        | false=>rfl
        | true=>exact False.elim (he ((hiff _).mp b.property e hf))
      simp only [extendLoop,dite_eq_right he,hb]
  right_inv:=by
    intro b
    funext e
    simp only [extendLoop,dite_eq_left e.property]

theorem orientationIndex_eq_loop_power
    (hiff : ∀b:Fin r→Bool,D.FlipPreserves b ↔ ∀e,b e=true→e∈loopEdges D) :
    D.orientationStabilizerIndex=2^(loopEdges D).card := by
  unfold MulticurveCutData.orientationStabilizerIndex
  rw [Nat.card_congr (loopFlipEquiv D hiff)]
  simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]

theorem loopEdges_eq_selfEdges (c : Fin D.components)
    (hStar : ∀e,∃b:Fin 2,D.edgeVertex (e,b)=c) : loopEdges D=selfEdges D c := by
  ext e
  rw [mem_loopEdges,mem_selfEdges]
  constructor
  · intro he b
    obtain ⟨a,ha⟩:=hStar e
    have hall : ∀d:Fin 2,D.edgeVertex (e,d)=D.edgeVertex (e,0) := by
      intro d
      fin_cases d
      · rfl
      · exact he.symm
    exact (hall b).trans ((hall a).symm.trans ha)
  · intro he
    exact (he 0).trans (he 1).symm

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {k g n : ℕ} (p : SlotPattern k) (h : Fin (Fintype.card (Vertex p))→ℕ)
  (o : RootedOrbits T (skeleton p) {root p} h (g:=g) (n:=n))

/-- The self-pair count is recovered from the SAME actual cut, before any
stabilizer cancellation. -/
theorem actual_loop_count : (loopEdges (T.cut o.val)).card=p.selfPairs := by
  let c:=rootVertex (skeleton p) {root p} h o (root p)
  rw [loopEdges_eq_selfEdges _ c (selected_actual_star T p h o)]
  have he:=CutSlot.selfPairs_eq (T.cut o.val) c (actualLab T p h o) (actual_exterior T p h o)
  change (CutSlot.pairs (T.cut o.val) c (actualLab T p h o)).card=_ at he
  rw [actual_pairs_original T p h o] at he
  exact he.symm

/-- Original large-genus source threshold, with all genuine loop flips. -/
theorem actual_source_orientationIndex
    (hlarge : 2*genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)) {root p} h+
      (Finset.univ\{root p}).card+16≤g) :
    (T.cut o.val).orientationStabilizerIndex=2^p.selfPairs := by
  rw [orientationIndex_eq_loop_power _ (by
    intro b
    simpa only [mem_loopEdges] using actual_cut_flipPreserves_iff T (skeleton p)
      (skeleton_connected p) {root p} (by simp) h hlarge o b),actual_loop_count T p h o]

/-- Correct full-G convention: reciprocal orientation index only. The
result does NOT assert that the source's global k! quotient receives an
additional factor 2^-sigma. That quotient is computed separately. -/
theorem actual_source_coefficient
    (hlarge : 2*genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)) {root p} h+
      (Finset.univ\{root p}).card+16≤g) :
    T.coefficient o.val=((2:ℝ≥0∞)^p.selfPairs)⁻¹ := by
  unfold MulticurveTopology.coefficient
  rw [actual_source_orientationIndex T p h o hlarge]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
end WP.V5.SlotQuotient

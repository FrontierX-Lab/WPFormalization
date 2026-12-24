import Papers.WP.Proof.Local.TwoRootNominal.Eligible

/-! The independent two-root decoder has a genuine finite skeleton,
independent of all genus and cusp allocations. No result field is introduced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.TwoRootSkeleton
open WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.Stage1.TwoRootNominal WP.V5.Stage1.TwoRootSplit WP.V5.CutEdgeReindex
variable {n r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
  (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)))

/-- Pure physical incidence only; zero genera and the empty cusp domain
are used only to read the already independent edge function. -/
def twoRootSkeleton : CutSkeleton r (Fintype.card (Vertex p)+1) where
  edgeVertex:=(nominalTwoCut p (fun _=>0) (fun i : Fin 0=>Fin.elim0 i) e 0 0 (fun i=>Fin.elim0 i)).edgeVertex

/-- The two ORIGINAL root genera remain independent. The auxiliary root
sum does not enter either one of them. -/
def twoRootGenera (gen : Fin (Fintype.card (Vertex p))→ℕ) (h0 h1 : ℕ) :
    Fin (Fintype.card (Vertex p)+1)→ℕ:=
  Fin.lastCases h1 (fun v=>if v=root p then h0 else gen v)

/-- Actual cusp labels retain the selected root colour, and all exterior
labels retain their old individual vertex assignment. -/
def twoRootCusps (cusps : Fin n→Fin (Fintype.card (Vertex p))) (col : Fin n→Fin 2) :
    Fin n→Fin (Fintype.card (Vertex p)+1):=
  fun i=>if cusps i=root p then
    if col i=0 then Fin.castSucc (root p) else Fin.last (Fintype.card (Vertex p))
    else Fin.castSucc (cusps i)

/-- Equality of the ORIGINAL finite descriptor values, not merely a
classification or an equal-cardinality witness. -/
theorem nominalTwoCut_eq_cutData (gen : Fin (Fintype.card (Vertex p))→ℕ)
    (cusps : Fin n→Fin (Fintype.card (Vertex p))) (h0 h1 : ℕ) (col : Fin n→Fin 2) :
    nominalTwoCut p gen cusps e h0 h1 col=
      (twoRootSkeleton p e).cutData (twoRootGenera p gen h0 h1) (twoRootCusps p cusps col):=rfl

def selectedRoots : Fin 2→Fin (Fintype.card (Vertex p)+1):=
  fun i=>if i=0 then Fin.castSucc (root p) else Fin.last (Fintype.card (Vertex p))

@[simp] theorem selectedRoots_zero : selectedRoots p 0=Fin.castSucc (root p):=by simp [selectedRoots]
@[simp] theorem selectedRoots_one : selectedRoots p 1=Fin.last (Fintype.card (Vertex p)):=by simp [selectedRoots]

theorem selectedRoots_injective : Function.Injective (selectedRoots p):=by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · have hh : Fin.castSucc (root p)=Fin.last (Fintype.card (Vertex p)):=h
    exact False.elim (Fin.castSucc_ne_last (root p) hh)
  · have hh : Fin.castSucc (root p)=Fin.last (Fintype.card (Vertex p)):=h.symm
    exact False.elim (Fin.castSucc_ne_last (root p) hh)
  · rfl

end WP.V5.Stage1.TwoRootSkeleton

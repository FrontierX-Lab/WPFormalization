import Papers.WP.Proof.Combinatorics.AnchoredLeading.Rigidity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v w z
namespace WP.V5.Stage1.AnchoredLeading
open WP.External WP.Critical

/-- Turn a TRUE original cut isomorphism into a realization of the SAME S.
This introduces no boundary end/MI/volume identification field. -/
def realizationOfIsomorphism {n r q : ℕ} (S : CutSkeleton r q) (a : Fin q → ℕ)
    (sigma : Fin n → Fin q) {D : MulticurveCutData n r}
    (I : D.Isomorphism (S.cutData a sigma)) : S.Realization D where
  vertices := I.vertexEquiv
  flip := I.flip
  edge_eq := I.edge_eq

lemma realizationOfIsomorphism_genus {n r q : ℕ} (S : CutSkeleton r q) (a : Fin q → ℕ)
    (sigma : Fin n → Fin q) {D : MulticurveCutData n r}
    (I : D.Isomorphism (S.cutData a sigma)) : (realizationOfIsomorphism S a sigma I).genus=a := by
  funext c
  change D.genus (I.vertexEquiv.symm c)=a c
  have h := I.genus_eq (I.vertexEquiv.symm c)
  change a (I.vertexEquiv (I.vertexEquiv.symm c))=D.genus (I.vertexEquiv.symm c) at h
  simpa only [I.vertexEquiv.apply_symm_apply] using h.symm

lemma realizationOfIsomorphism_cusps {n r q : ℕ} (S : CutSkeleton r q) (a : Fin q → ℕ)
    (sigma : Fin n → Fin q) {D : MulticurveCutData n r}
    (I : D.Isomorphism (S.cutData a sigma)) : (realizationOfIsomorphism S a sigma I).cusps=sigma := by
  funext j
  exact I.cusp_eq j

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r q : ℕ} (S : CutSkeleton r q) (a : Fin q → ℕ)

/-- ACTUAL original multicurve classes of the prescribed individually edge-
labelled skeleton AND named component genera. Genus anchoring is ordinary
class data, not an estimate or desired formula supplied as a source field. -/
def AnchoredOrbits := {o : T.Orbit g n r // ∃ R : S.Realization (T.cut o), R.genus=a}

instance : Fintype (AnchoredOrbits T S a (g:=g) (n:=n)) :=
  inferInstanceAs (Fintype {o : T.Orbit g n r // ∃ R : S.Realization (T.cut o), R.genus=a})

def anchoredRealization (o : AnchoredOrbits T S a (g:=g) (n:=n)) : S.Realization (T.cut o.val) :=
  Classical.choose o.property

lemma anchoredRealization_genus (o : AnchoredOrbits T S a (g:=g) (n:=n)) :
    (anchoredRealization T S a o).genus=a := Classical.choose_spec o.property

def anchoredCusps (o : AnchoredOrbits T S a (g:=g) (n:=n)) : Fin n → Fin q :=
  (anchoredRealization T S a o).cusps

/-- The original cut, same actual edge labels and same anchored genera. -/
def anchoredIsomorphism (o : AnchoredOrbits T S a (g:=g) (n:=n)) :
    (T.cut o.val).Isomorphism (S.cutData a (anchoredCusps T S a o)) := by
  have I := (anchoredRealization T S a o).isomorphism
  rw [anchoredRealization_genus] at I
  exact I

/-- Actual cut classification makes anchored original cusp maps injective.
No class-count or bijection conclusion is a premise. -/
theorem anchoredCusps_injective : Function.Injective (anchoredCusps T S a (g:=g) (n:=n)) := by
  intro o p he
  have io := anchoredIsomorphism T S a o
  have ip := anchoredIsomorphism T S a p
  rw [he] at io
  apply Subtype.ext
  exact T.cut_classifies o.val p.val ⟨io.trans ip.symm⟩

/-- Every anchored cusp map satisfies actual original component stability,
derived from T.cut_stable and the real cut isomorphism. -/
lemma anchoredCusps_stable (o : AnchoredOrbits T S a (g:=g) (n:=n)) :
    ∀ i, Stable ((S.cutData a (anchoredCusps T S a o)).genus i)
      ((S.cutData a (anchoredCusps T S a o)).boundaryCount i) :=
  by
    have hs := (anchoredRealization T S a o).stable (T.cut_stable o.val)
    rw [anchoredRealization_genus] at hs
    exact hs

end WP.V5.Stage1.AnchoredLeading

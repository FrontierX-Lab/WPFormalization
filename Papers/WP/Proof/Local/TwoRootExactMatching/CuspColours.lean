import Papers.WP.Proof.Local.TwoRootExactMatching.Normalization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.JointMatchingExact
open WP.External WP.V5.Local WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootNominal WP.V5.Stage1.TwoRootSplit WP.V5.Stage1.JointMatching

/-- Ordinary finite cusp-colour rigidity; no result about matching inverses
or numbers of labels is supplied as an assumption. -/
theorem cusp_colour_rigid {q N n:ℕ}(c:Fin q)(w:Fin N)(v:Fin q≃Fin (N+1))
    (hroot:v c=Fin.castSucc w)(old:Fin n→Fin q)(cs:Fin n→Fin N)(col:Fin n→Fin 2)
    (hUnused:∀i,cs i≠w→col i=1)
    (hMap:∀i,v (old i)=if cs i=w then
      if col i=0 then Fin.castSucc w else Fin.last N else Fin.castSucc (cs i))
    (i:Fin n):col i=(if old i=c then 0 else 1) := by
  have hI:=hMap i
  by_cases hi:cs i=w
  · rw [ite_eq_left hi] at hI
    by_cases hz:col i=0
    · rw [ite_eq_left hz] at hI
      have hc:old i=c:=v.injective (hI.trans hroot.symm)
      simp only [hc,ite_true,hz]
    · rw [ite_eq_right hz] at hI
      have hne:old i≠c:=by
        intro hc
        rw [hc,hroot] at hI
        exact (ne_of_lt (Fin.castSucc_lt_last w)) hI
      have hc1:col i=1:=by
        apply Fin.ext
        have hlt:(col i).val<2:=(col i).isLt
        have hn:(col i).val≠0:=fun h=>hz (Fin.ext h)
        omega
      simp only [ite_eq_right hne,hc1]
  · rw [ite_eq_right hi] at hI
    have hne:old i≠c:=by
      intro hc
      rw [hc,hroot] at hI
      exact hi ((Fin.castSucc_injective _ hI).symm)
    simp only [ite_eq_right hne,hUnused i hi]

variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)
 (p:SlotPattern (k1+k2))(M:NormalMatching (k1:=k1) (k2:=k2) D c d p)

/-- The complete normal matching also fixes EVERY original cusp colour,
including the unused outside-root coordinates. -/
theorem normal_cusp_colour (i:Fin n):M.2.2.2.1 i=originalCuspColours D c i := by
  rcases M with ⟨gen,cs,e,col,I,h0,h1,hgen,hUnused⟩
  change col i=(if D.cuspVertex i=c then 0 else 1)
  apply cusp_colour_rigid c (root p) I.vertexEquiv h0 D.cuspVertex cs col hUnused ?_ i
  intro a
  have hI:=I.cusp_eq a
  change I.vertexEquiv (D.cuspVertex a)=
    (if cs a=root p then if col a=0 then Fin.castSucc (root p)
      else Fin.last (Fintype.card (Vertex p)) else Fin.castSucc (cs a)) at hI
  exact hI

end WP.V5.Stage1.JointMatchingExact

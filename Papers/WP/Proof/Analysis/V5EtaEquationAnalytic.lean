import Papers.WP.Proof.Analysis.V5SourceEtaTail
import Papers.WP.Proof.Analysis.PoissonPhaseEta

noncomputable section
namespace WP.Analysis.V5
open Filter
open scoped Topology

lemma poissonEtaEquation_analytic (x Q : ℂ → ℂ) (D : ℂ × ℂ → ℂ) (L : ℂ → ℂ)
    (hx : AnalyticAt ℂ x 0) (hQ : AnalyticAt ℂ Q 0) (hD : AnalyticAt ℂ D 0)
    (hL : AnalyticAt ℂ L 0) (hx0 : x 0 = 0) (hQne : Q 0 ≠ 0) :
    AnalyticAt ℂ (poissonEtaEquation x Q D L) ((0:ℂ × ℂ),D 0) := by
  let p0:(ℂ × ℂ) × ℂ:=(0,D 0)
  let Eqt:=poissonEtaEquation x Q D L
  let a:((ℂ × ℂ) × ℂ) → ℂ:=fun p=>p.1.2
  let z:((ℂ × ℂ) × ℂ) → ℂ:=fun p=>p.1.1
  let b:((ℂ × ℂ) × ℂ) → ℂ:=fun p=>p.2
  have ha:AnalyticAt ℂ a p0:=by
    have hh:AnalyticAt ℂ (fun q:ℂ × ℂ=>q.2) p0.1:=analyticAt_snd
    exact hh.comp (f:=fun p:(ℂ × ℂ) × ℂ=>p.1) analyticAt_fst
  have hz:AnalyticAt ℂ z p0:=by
    have hh:AnalyticAt ℂ (fun q:ℂ × ℂ=>q.1) p0.1:=analyticAt_fst
    exact hh.comp (f:=fun p:(ℂ × ℂ) × ℂ=>p.1) analyticAt_fst
  have hb:AnalyticAt ℂ b p0:=analyticAt_snd
  have hxA:AnalyticAt ℂ (fun p=>x (a p)) p0:=hx.comp (f:=a) ha
  have hQA:AnalyticAt ℂ (fun p=>Q (a p)) p0:=hQ.comp (f:=a) ha
  have hDfst:AnalyticAt ℂ (fun p:(ℂ × ℂ) × ℂ=>D p.1) p0:=
    hD.comp (f:=fun p:(ℂ × ℂ) × ℂ=>p.1) analyticAt_fst
  have hQAne:Q (a p0)≠0:=hQne
  have hratio:AnalyticAt ℂ (fun p=>b p/Q (a p)) p0:=hb.div hQA hQAne
  let arg:((ℂ × ℂ) × ℂ) → ℂ:=fun p=>(z p-x (a p))*b p/Q (a p)
  have harg:AnalyticAt ℂ arg p0:=((hz.sub hxA).mul hb).div hQA hQAne
  have harg0:arg p0=0:=by simp[arg,p0,z,a,b,hx0]
  have hLa:AnalyticAt ℂ (fun p=>L (arg p)) p0:=by
    have hh:AnalyticAt ℂ L (arg p0):=by rw[harg0];exact hL
    exact hh.comp (f:=arg) harg
  have hE:AnalyticAt ℂ Eqt p0:=by
    exact (hDfst.sub hb).add ((ha.mul (hratio.pow 2)).mul hLa)
  exact hE

end WP.Analysis.V5

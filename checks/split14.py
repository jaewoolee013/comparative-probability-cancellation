"""Keep each original t14_i statement identical. Prove it with smaller kernel reductions.
Only proof terms for t14_0 through t14_8 change. No certificate, model, or definition changes.
Uses the supplied theorem PFN.chkP_node to combine branches, with all arithmetic checked by Lean.
"""
import re,sys,ast
from pathlib import Path
src=Path('lean')
def divide(out,levels=3):
    for k in range(9):
        f='F14_'+str(k)+'.lean'
        s=(src/f).read_text()
        th='t14_'+str(k)
        head,body=s.split('theorem '+th+' : ')
        term,tail=body.split(' := by decide +kernel')
        match=re.fullmatch(r'chkP (\d+) T14 K14 (\[.*?\]) (\[.*?\]) (\d+) (\d+) = true',term)
        B,P,R,S,C=match.groups()
        ps=ast.literal_eval(P);rs=ast.literal_eval(R)
        parts=[]
        def node(name,p,r,v,c,depth):
            goal=f'chkP {B} T14 K14 {p} {r} {v} {c} = true'
            if depth==0:
                proof='by decide +kernel'
            else:
                for i in (1,2,0):
                    node(name+'_'+str(i),p[1:],r[1:],v+i*p[0],3*c+i,depth-1)
                proof=(f'chkP_node (s1:={v+p[0]}) (s2:={v+2*p[0]}) (c0:={3*c}) (c1:={3*c+1}) (c2:={3*c+2})'
                       f' (by decide) (by decide) (by decide) (by decide) (by decide) {name}_1 {name}_2 {name}_0')
            if depth==levels:
                assert goal.replace(' ','')==term.replace(' ','')
                goal=term
            parts.append('theorem '+name+' : '+goal+' := '+proof)
        node(th,ps,rs,int(S),int(C),levels)
        (out/f).write_text(head+'\n'.join(parts)+tail)
if __name__=='__main__':divide(Path(sys.argv[1]))

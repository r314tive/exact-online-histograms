exec(open('newton.py').read().rsplit("if __name__",1)[0].replace('pp(z)*x','pp(z)*(z-D+1)').replace('1/x-dp(z)','-1/(z-D+1)-dp(z)').replace('g=-dp(z)','g=-dp(z)-1/(z-D+1)'))
if __name__=="__main__":
 for r in (-13/105,-.1,-.08,-.06,-.04,-.02,-.01,-.001,.001,.01,.02,.03,.04,.05,.06,.07,3/35):
  print(round(r,3),newton(8,(1,r,-.4-r),12))

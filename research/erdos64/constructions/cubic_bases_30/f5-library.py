orders=(15,15,15,7,7,7,3,1)
def costs(t,j):
 if t<3:return 4+2*(t==j)
 if t<6:return 3+(t-3==j)
 return 2 if t==6 else 1
def arms(t,j):
 if t<3:return 2 if t==j else 6
 if t<6:return 2 if t-3==j else 4
 return 2 if t==6 else 1
